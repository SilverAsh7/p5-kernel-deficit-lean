/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonRearrangement
import Schoenflies.PrePolygonSep
import Mathlib

/-!
# Generic real-coordinate winding core for polygon orientation

This off-aggregate scratch module ports the ray-crossing and Green-identity
spine of `rkirov/jordan_pick` from lattice vertices to arbitrary points of
`ℝ × ℝ`.  The source is Apache-2.0, commit
`b141748` of <https://github.com/rkirov/jordan_pick>; the port deliberately
does not import or instantiate its lattice-only polygon theorems.

The definitions and lemmas below are independent of polygon simplicity.
They are the analytic half of the orientation bridge: the integral of the
integer ray-crossing winding is the signed shoelace area.  The remaining
topological half is to identify the winding value of the bounded Jordan
component and its local side at an edge.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonWindingOrientationScratch

/-- A cyclic polygon with arbitrary real coordinates.  The positive-cardinality
field is structural only; no lattice or simplicity hypothesis is present. -/
structure RealCycle where
  n : ℕ
  pos : 0 < n
  vert : ZMod n → ℝ × ℝ

namespace RealCycle

variable (P : RealCycle)

instance : NeZero P.n := ⟨P.pos.ne'⟩

/-- The planar determinant on pair coordinates. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The closed segment forming cyclic edge `i`. -/
def edgeSeg (i : ZMod P.n) : Set (ℝ × ℝ) :=
  segment ℝ (P.vert i) (P.vert (i + 1))

/-- The finite polygonal boundary. -/
def boundary : Set (ℝ × ℝ) := ⋃ i, P.edgeSeg i

/-- Standard signed rightward-ray contribution of the directed edge `a → b`
at `q`.  The half-open height convention cancels adjacent vertex events. -/
noncomputable def edgeWind (a b q : ℝ × ℝ) : ℤ :=
  if a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a) then 1
  else if b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0 then -1
  else 0

/-- Integer ray-crossing winding of an arbitrary real-coordinate cycle. -/
noncomputable def winding (q : ℝ × ℝ) : ℤ :=
  ∑ i, edgeWind (P.vert i) (P.vert (i + 1)) q

/-- Signed shoelace area. -/
noncomputable def shoelace : ℝ :=
  (∑ i, cross (P.vert i) (P.vert (i + 1))) / 2

lemma edgeWind_eq_zero_of_above (a b q : ℝ × ℝ)
    (ha : a.2 ≤ q.2) (hb : b.2 ≤ q.2) : edgeWind a b q = 0 := by
  unfold edgeWind
  have h1 : ¬ (a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)) := by
    rintro ⟨_, h, _⟩
    linarith
  have h2 : ¬ (b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0) := by
    rintro ⟨_, h, _⟩
    linarith
  rw [if_neg h1, if_neg h2]

lemma edgeWind_eq_zero_of_below (a b q : ℝ × ℝ)
    (ha : q.2 < a.2) (hb : q.2 < b.2) : edgeWind a b q = 0 := by
  unfold edgeWind
  have h1 : ¬ (a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)) := by
    rintro ⟨h, _, _⟩
    linarith
  have h2 : ¬ (b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0) := by
    rintro ⟨h, _, _⟩
    linarith
  rw [if_neg h1, if_neg h2]

lemma edgeWind_eq_zero_of_eq_height (a b q : ℝ × ℝ) (h : a.2 = b.2) :
    edgeWind a b q = 0 := by
  unfold edgeWind
  have h1 : ¬ (a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)) := by
    rintro ⟨ha, hb, _⟩
    rw [← h] at hb
    linarith
  have h2 : ¬ (b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0) := by
    rintro ⟨ha, hb, _⟩
    rw [h] at hb
    linarith
  rw [if_neg h1, if_neg h2]

lemma edgeWind_eq_zero_of_right (a b q : ℝ × ℝ)
    (ha : a.1 < q.1) (hb : b.1 < q.1) : edgeWind a b q = 0 := by
  unfold edgeWind cross
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 : ¬ (a.2 ≤ q.2 ∧ q.2 < b.2 ∧
      0 < (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)) := by
    rintro ⟨ha2, hb2, h3⟩
    nlinarith [
      mul_pos (show (0 : ℝ) < b.2 - q.2 by linarith)
        (show (0 : ℝ) < q.1 - a.1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ q.2 - a.2 by linarith)
        (show (0 : ℝ) ≤ q.1 - b.1 by linarith)]
  have h2 : ¬ (b.2 ≤ q.2 ∧ q.2 < a.2 ∧
      (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) < 0) := by
    rintro ⟨ha2, hb2, h3⟩
    nlinarith [
      mul_nonneg (show (0 : ℝ) ≤ q.2 - b.2 by linarith)
        (show (0 : ℝ) ≤ q.1 - a.1 by linarith),
      mul_pos (show (0 : ℝ) < a.2 - q.2 by linarith)
        (show (0 : ℝ) < q.1 - b.1 by linarith)]
  rw [if_neg h1, if_neg h2]

lemma edgeWind_far_left (a b q : ℝ × ℝ) (ha : q.1 < a.1) (hb : q.1 < b.1) :
    edgeWind a b q =
      (if q.2 < b.2 then (1 : ℤ) else 0) -
        (if q.2 < a.2 then 1 else 0) := by
  unfold edgeWind cross
  simp only [Prod.fst_sub, Prod.snd_sub]
  set X := (b.1 - a.1) * (q.2 - a.2) -
    (b.2 - a.2) * (q.1 - a.1) with hX
  have up : a.2 ≤ q.2 → q.2 < b.2 → 0 < X := by
    intro h1 h2
    nlinarith [
      mul_pos (show (0 : ℝ) < b.2 - q.2 by linarith)
        (show (0 : ℝ) < a.1 - q.1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ q.2 - a.2 by linarith)
        (show (0 : ℝ) ≤ b.1 - q.1 by linarith)]
  have dn : b.2 ≤ q.2 → q.2 < a.2 → X < 0 := by
    intro h1 h2
    nlinarith [
      mul_pos (show (0 : ℝ) < a.2 - q.2 by linarith)
        (show (0 : ℝ) < b.1 - q.1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ q.2 - b.2 by linarith)
        (show (0 : ℝ) ≤ a.1 - q.1 by linarith)]
  by_cases h1 : q.2 < a.2 <;> by_cases h2 : q.2 < b.2
  · rw [if_neg (by rintro ⟨h, _, _⟩; linarith),
      if_neg (by rintro ⟨h, _, _⟩; linarith)]
    simp [h1, h2]
  · rw [if_neg (by rintro ⟨h, _, _⟩; linarith),
      if_pos ⟨not_lt.mp h2, h1, dn (not_lt.mp h2) h1⟩]
    simp [h1, h2]
  · rw [if_pos ⟨not_lt.mp h1, h2, up (not_lt.mp h1) h2⟩]
    simp [h1, h2]
  · rw [if_neg (by rintro ⟨_, h, _⟩; linarith),
      if_neg (by rintro ⟨_, h, _⟩; linarith)]
    simp [h1, h2]

lemma winding_eq_zero_of_right (q : ℝ × ℝ)
    (h : ∀ i, (P.vert i).1 < q.1) : P.winding q = 0 := by
  unfold winding
  refine Finset.sum_eq_zero fun i _ => ?_
  exact edgeWind_eq_zero_of_right _ _ _ (h i) (h (i + 1))

lemma winding_eq_zero_of_left (q : ℝ × ℝ)
    (h : ∀ i, q.1 < (P.vert i).1) : P.winding q = 0 := by
  classical
  set g : ZMod P.n → ℤ := fun i => if q.2 < (P.vert i).2 then 1 else 0 with hg
  have key : ∀ i, edgeWind (P.vert i) (P.vert (i + 1)) q = g (i + 1) - g i := by
    intro i
    exact edgeWind_far_left _ _ _ (h i) (h (i + 1))
  unfold winding
  have reindex : (∑ i, g (i + 1)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod P.n)) g
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib,
    reindex, sub_self]

lemma winding_eq_zero_of_above (q : ℝ × ℝ)
    (h : ∀ i, (P.vert i).2 ≤ q.2) : P.winding q = 0 := by
  unfold winding
  refine Finset.sum_eq_zero fun i _ => ?_
  exact edgeWind_eq_zero_of_above _ _ _ (h i) (h (i + 1))

lemma winding_eq_zero_of_below (q : ℝ × ℝ)
    (h : ∀ i, q.2 < (P.vert i).2) : P.winding q = 0 := by
  unfold winding
  refine Finset.sum_eq_zero fun i _ => ?_
  exact edgeWind_eq_zero_of_below _ _ _ (h i) (h (i + 1))

lemma edgeWind_mem (a b q : ℝ × ℝ) :
    edgeWind a b q = -1 ∨ edgeWind a b q = 0 ∨ edgeWind a b q = 1 := by
  unfold edgeWind
  split_ifs <;> simp

theorem abs_winding_le (q : ℝ × ℝ) : |P.winding q| ≤ (P.n : ℤ) := by
  unfold winding
  have hb : ∀ i ∈ (Finset.univ : Finset (ZMod P.n)),
      |edgeWind (P.vert i) (P.vert (i + 1)) q| ≤ 1 := by
    intro i _
    rcases edgeWind_mem (P.vert i) (P.vert (i + 1)) q with h | h | h <;>
      rw [h] <;> decide
  calc
    |∑ i, edgeWind (P.vert i) (P.vert (i + 1)) q|
        ≤ ∑ i, |edgeWind (P.vert i) (P.vert (i + 1)) q| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ZMod P.n, (1 : ℤ) := Finset.sum_le_sum hb
    _ = (P.n : ℤ) := by simp [ZMod.card]

lemma measurable_winding : Measurable P.winding := by
  unfold winding
  refine Finset.measurable_sum _ fun i _ => ?_
  unfold edgeWind cross
  refine Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)
  · measurability
  · measurability

lemma measurable_winding_real : Measurable (fun q => (P.winding q : ℝ)) := by
  have h := measurable_winding P
  measurability

lemma boundary_isCompact : IsCompact P.boundary := by
  unfold boundary edgeSeg
  refine isCompact_iUnion fun i => ?_
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma boundary_isClosed : IsClosed P.boundary := (boundary_isCompact P).isClosed

/-- The real support of winding is bounded by the coordinate box of the
vertices. -/
theorem windingSupport_bounded :
    Bornology.IsBounded {q : ℝ × ℝ | P.winding q ≠ 0} := by
  classical
  have hne : (Finset.univ.image fun i => (P.vert i).1).Nonempty :=
    Finset.univ_nonempty.image _
  have hne2 : (Finset.univ.image fun i => (P.vert i).2).Nonempty :=
    Finset.univ_nonempty.image _
  set xm := (Finset.univ.image fun i => (P.vert i).1).min' hne
  set xM := (Finset.univ.image fun i => (P.vert i).1).max' hne
  set ym := (Finset.univ.image fun i => (P.vert i).2).min' hne2
  set yM := (Finset.univ.image fun i => (P.vert i).2).max' hne2
  have hxm : ∀ i, xm ≤ (P.vert i).1 := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hxM : ∀ i, (P.vert i).1 ≤ xM := fun i =>
    Finset.le_max'
      (Finset.univ.image fun j : ZMod P.n => (P.vert j).1) (P.vert i).1
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hym : ∀ i, ym ≤ (P.vert i).2 := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hyM : ∀ i, (P.vert i).2 ≤ yM := fun i =>
    Finset.le_max'
      (Finset.univ.image fun j : ZMod P.n => (P.vert j).2) (P.vert i).2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (isCompact_Icc (a := (xm, ym)) (b := (xM, yM))).isBounded.subset ?_
  intro q hw
  have ha : ∃ i, q.2 < (P.vert i).2 := by
    by_contra hc
    push Not at hc
    exact hw (winding_eq_zero_of_above P q hc)
  have hb : ∃ i, (P.vert i).2 ≤ q.2 := by
    by_contra hc
    push Not at hc
    exact hw (winding_eq_zero_of_below P q hc)
  have hr : ∃ i, q.1 ≤ (P.vert i).1 := by
    by_contra hc
    push Not at hc
    exact hw (winding_eq_zero_of_right P q hc)
  have hl : ∃ i, (P.vert i).1 ≤ q.1 := by
    by_contra hc
    push Not at hc
    exact hw (winding_eq_zero_of_left P q hc)
  obtain ⟨ia, hia⟩ := ha
  obtain ⟨ib, hib⟩ := hb
  obtain ⟨ir, hir⟩ := hr
  obtain ⟨il, hil⟩ := hl
  simp only [Set.mem_Icc, Prod.le_def]
  exact ⟨⟨(hxm il).trans hil, (hym ib).trans hib⟩,
    hir.trans (hxM ir), (le_of_lt hia).trans (hyM ia)⟩

theorem windingSupport_volume_ne_top :
    volume {q : ℝ × ℝ | P.winding q ≠ 0} ≠ ⊤ :=
  (windingSupport_bounded P).measure_lt_top.ne

theorem winding_integrable : Integrable (fun q => (P.winding q : ℝ)) := by
  have hS : MeasurableSet {q : ℝ × ℝ | P.winding q ≠ 0} :=
    (measurable_winding P (measurableSet_singleton 0)).compl
  have hSμ : volume {q : ℝ × ℝ | P.winding q ≠ 0} < ⊤ :=
    lt_top_iff_ne_top.mpr (windingSupport_volume_ne_top P)
  refine Integrable.mono'
    (g := {q : ℝ × ℝ | P.winding q ≠ 0}.indicator fun _ => (P.n : ℝ))
    ?_ (measurable_winding_real P).aestronglyMeasurable ?_
  · rw [integrable_indicator_iff hS]
    letI : Fact (volume {q : ℝ × ℝ | P.winding q ≠ 0} < ⊤) := ⟨hSμ⟩
    exact integrable_const _
  · filter_upwards with q
    by_cases hq : P.winding q = 0
    · simp [hq]
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast abs_winding_le P q

lemma sum_cross_eq_two_shoelace :
    (∑ i, cross (P.vert i) (P.vert (i + 1))) = 2 * P.shoelace := by
  unfold shoelace
  ring

/-- The `x` coordinate at which a nonhorizontal edge meets height `y`. -/
noncomputable def crossThreshold (a b : ℝ × ℝ) (y : ℝ) : ℝ :=
  a.1 + (b.1 - a.1) * (y - a.2) / (b.2 - a.2)

lemma edgeWind_eq_one_iff (a b q : ℝ × ℝ) :
    edgeWind a b q = 1 ↔
      a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a) := by
  constructor
  · intro h
    unfold edgeWind at h
    by_cases h1 : a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)
    · exact h1
    · rw [if_neg h1] at h
      split_ifs at h
      all_goals simp_all
  · intro h
    unfold edgeWind
    rw [if_pos h]

lemma edgeWind_eq_neg_one_iff (a b q : ℝ × ℝ) :
    edgeWind a b q = -1 ↔
      b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0 := by
  constructor
  · intro h
    unfold edgeWind at h
    by_cases h1 : a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)
    · rw [if_pos h1] at h
      exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross (b - a) (q - a) < 0
      · exact h2
      · rw [if_neg h2] at h
        exact absurd h (by decide)
  · intro h
    unfold edgeWind
    have h1 : ¬ (a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < cross (b - a) (q - a)) := by
      rintro ⟨_, _, hc⟩
      linarith [h.2.2]
    rw [if_neg h1, if_pos h]

lemma edgeWind_eq_one_imp (a b q : ℝ × ℝ) (h : edgeWind a b q = 1) :
    a.2 ≤ q.2 ∧ q.2 < b.2 := by
  exact ⟨((edgeWind_eq_one_iff a b q).mp h).1,
    ((edgeWind_eq_one_iff a b q).mp h).2.1⟩

lemma edgeWind_eq_neg_one_imp (a b q : ℝ × ℝ) (h : edgeWind a b q = -1) :
    b.2 ≤ q.2 ∧ q.2 < a.2 := by
  exact ⟨((edgeWind_eq_neg_one_iff a b q).mp h).1,
    ((edgeWind_eq_neg_one_iff a b q).mp h).2.1⟩

lemma cross_crossThreshold (a b : ℝ × ℝ) (y : ℝ) (hne : b.2 ≠ a.2) :
    cross (b - a) ((crossThreshold a b y, y) - a) = 0 := by
  have hd : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hne
  unfold cross crossThreshold
  simp only [Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

lemma cross_pos_iff_lt_threshold (a b : ℝ × ℝ) (y x : ℝ)
    (hlt : a.2 < b.2) :
    0 < cross (b - a) ((x, y) - a) ↔ x < crossThreshold a b y := by
  have hd : (0 : ℝ) < b.2 - a.2 := by linarith
  unfold cross crossThreshold
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

lemma cross_neg_iff_lt_threshold (a b : ℝ × ℝ) (y x : ℝ)
    (hlt : b.2 < a.2) :
    cross (b - a) ((x, y) - a) < 0 ↔ x < crossThreshold a b y := by
  have hd : b.2 - a.2 < 0 := by linarith
  unfold cross crossThreshold
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [← sub_lt_iff_lt_add', lt_div_iff_of_neg hd]
  constructor <;> intro h <;> nlinarith

lemma edgeWind_eq_indicator_up (a b : ℝ × ℝ) (y x : ℝ)
    (h1 : a.2 < y) (h2 : y < b.2) :
    edgeWind a b (x, y) = if x < crossThreshold a b y then 1 else 0 := by
  by_cases hx : x < crossThreshold a b y
  · rw [if_pos hx]
    exact (edgeWind_eq_one_iff a b (x, y)).mpr
      ⟨le_of_lt h1, h2,
        (cross_pos_iff_lt_threshold a b y x (by linarith)).mpr hx⟩
  · rw [if_neg hx]
    rcases edgeWind_mem a b (x, y) with h | h | h
    · exfalso
      have hh : y < a.2 := (edgeWind_eq_neg_one_imp a b (x, y) h).2
      linarith
    · exact h
    · exfalso
      have hc := ((edgeWind_eq_one_iff a b (x, y)).mp h).2.2
      exact hx ((cross_pos_iff_lt_threshold a b y x (by linarith)).mp hc)

lemma edgeWind_eq_indicator_down (a b : ℝ × ℝ) (y x : ℝ)
    (h1 : b.2 < y) (h2 : y < a.2) :
    edgeWind a b (x, y) = if x < crossThreshold a b y then -1 else 0 := by
  by_cases hx : x < crossThreshold a b y
  · rw [if_pos hx]
    exact (edgeWind_eq_neg_one_iff a b (x, y)).mpr
      ⟨le_of_lt h1, h2,
        (cross_neg_iff_lt_threshold a b y x (by linarith)).mpr hx⟩
  · rw [if_neg hx]
    rcases edgeWind_mem a b (x, y) with h | h | h
    · exfalso
      have hc := ((edgeWind_eq_neg_one_iff a b (x, y)).mp h).2.2
      exact hx ((cross_neg_iff_lt_threshold a b y x (by linarith)).mp hc)
    · exact h
    · exfalso
      have hh : y < b.2 := (edgeWind_eq_one_imp a b (x, y) h).2
      linarith

lemma edgeWind_spanning_eq (a b : ℝ × ℝ) (x y : ℝ)
    (h : (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)) :
    edgeWind a b (x, y) =
      (if y < b.2 then (1 : ℤ) else -1) *
        (if x < crossThreshold a b y then 1 else 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2, edgeWind_eq_indicator_up a b y x h1 h2, one_mul]
  · rw [if_neg (not_lt.mpr (le_of_lt h1)),
      edgeWind_eq_indicator_down a b y x h1 h2]
    split_ifs <;> ring

lemma edgeWind_generic (a b : ℝ × ℝ) (x y : ℝ)
    (ha : a.2 ≠ y) (hb : b.2 ≠ y) :
    edgeWind a b (x, y) =
      if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℤ) else -1) *
          (if x < crossThreshold a b y then 1 else 0)
      else 0 := by
  by_cases hspan : (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)
  · rw [if_pos hspan]
    exact edgeWind_spanning_eq a b x y hspan
  · rw [if_neg hspan]
    rcases edgeWind_mem a b (x, y) with h | h | h
    · exfalso
      apply hspan
      have hr := edgeWind_eq_neg_one_imp a b (x, y) h
      exact Or.inr ⟨lt_of_le_of_ne hr.1 hb, hr.2⟩
    · exact h
    · exfalso
      apply hspan
      have hr := edgeWind_eq_one_imp a b (x, y) h
      exact Or.inl ⟨lt_of_le_of_ne hr.1 ha, hr.2⟩

lemma winding_generic_sum (x y : ℝ) (hy : ∀ i, (P.vert i).2 ≠ y) :
    P.winding (x, y) = ∑ i,
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℤ) else -1) *
          (if x < crossThreshold (P.vert i) (P.vert (i + 1)) y then 1 else 0)
      else 0) := by
  unfold winding
  exact Finset.sum_congr rfl fun i _ =>
    edgeWind_generic _ _ x y (hy i) (hy (i + 1))

lemma winding_integral_fubini :
    (∫ q, (P.winding q : ℝ)) = ∫ x, ∫ y, (P.winding (x, y) : ℝ) := by
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  exact MeasureTheory.integral_prod _
    (by rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]; exact winding_integrable P)

lemma winding_integral_fubini' :
    (∫ q, (P.winding q : ℝ)) = ∫ y, ∫ x, (P.winding (x, y) : ℝ) := by
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  exact MeasureTheory.integral_prod_symm _
    (by rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]; exact winding_integrable P)

lemma integral_indicator_Ico (a b : ℝ) (h : b ≤ a) :
    (∫ x, (Set.Ico b a).indicator (fun _ => (1 : ℝ)) x) = a - b := by
  rw [MeasureTheory.integral_indicator_const 1 measurableSet_Ico,
    smul_eq_mul, mul_one]
  exact Real.volume_real_Ico_of_le h

lemma crossThreshold_integral (a b : ℝ × ℝ) (hne : a.2 ≠ b.2) :
    (∫ y in a.2..b.2, crossThreshold a b y) =
      (b.2 - a.2) * (a.1 + b.1) / 2 := by
  have hd : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hderiv : ∀ y ∈ Set.uIcc a.2 b.2,
      HasDerivAt
        (fun y => a.1 * y + (b.1 - a.1) / (b.2 - a.2) *
          ((y - a.2) ^ 2 / 2))
        (crossThreshold a b y) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => a.1 * y) a.1 y := by
      simpa using (hasDerivAt_id y).const_mul a.1
    have hg : HasDerivAt (fun y : ℝ => (y - a.2) ^ 2 / 2) (y - a.2) y := by
      simpa using (((hasDerivAt_id y).sub_const a.2).pow 2).div_const 2
    have h2 := hg.const_mul ((b.1 - a.1) / (b.2 - a.2))
    have hct : crossThreshold a b y =
        a.1 + (b.1 - a.1) / (b.2 - a.2) * (y - a.2) := by
      simp only [crossThreshold]
      ring
    rw [hct]
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by simp only [crossThreshold]; fun_prop :
      Continuous fun y => crossThreshold a b y).intervalIntegrable a.2 b.2)]
  field_simp
  ring

lemma integral_Iio_indicator_sub (a b : ℝ) (h : b ≤ a) :
    (∫ x, ((Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x)) = a - b := by
  rw [show (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) =
      (Set.Ico b a).indicator (fun _ => (1 : ℝ)) from ?_]
  · exact integral_indicator_Ico a b h
  · funext x
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
    by_cases h1 : x < a <;> by_cases h2 : x < b <;> simp_all <;> linarith

lemma integrable_Iio_indicator_sub (a b : ℝ) (h : b ≤ a) :
    Integrable (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) := by
  rw [show (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) =
      (Set.Ico b a).indicator (fun _ => (1 : ℝ)) from ?_]
  · rw [integrable_indicator_iff measurableSet_Ico]
    letI : Fact (volume (Set.Ico b a) < ⊤) := ⟨by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top⟩
    exact integrable_const _
  · funext x
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
    by_cases h1 : x < a <;> by_cases h2 : x < b <;> simp_all <;> linarith

lemma winding_real_generic_sum (x y : ℝ) (hy : ∀ i, (P.vert i).2 ≠ y) :
    (P.winding (x, y) : ℝ) = ∑ i,
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
          (if x < crossThreshold (P.vert i) (P.vert (i + 1)) y then 1 else 0)
      else 0) := by
  rw [winding_generic_sum P x y hy, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> push_cast <;> ring

/-- At a generic height the signed up/down edge signs telescope around the
cycle. -/
lemma sum_sign_eq_zero (y : ℝ) (hy : ∀ i, (P.vert i).2 ≠ y) :
    (∑ i, (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) else 0)) = 0 := by
  classical
  have key : ∀ i,
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) else 0) =
        (if (P.vert i).2 ≤ y ∧ y < (P.vert (i + 1)).2 then (1 : ℝ) else 0) -
          (if (P.vert (i + 1)).2 ≤ y ∧ y < (P.vert i).2 then (1 : ℝ) else 0) := by
    intro i
    have hi := hy i
    have hj := hy (i + 1)
    by_cases hup : (P.vert i).2 < y ∧ y < (P.vert (i + 1)).2
    · rw [if_pos (Or.inl hup), if_pos hup.2,
        if_pos ⟨le_of_lt hup.1, hup.2⟩,
        if_neg (fun h => absurd h.2 (not_lt.mpr (le_of_lt hup.1)))]
      ring
    · by_cases hdn : (P.vert (i + 1)).2 < y ∧ y < (P.vert i).2
      · rw [if_pos (Or.inr hdn), if_neg (not_lt.mpr (le_of_lt hdn.1)),
          if_neg (fun h => absurd h.2 (not_lt.mpr (le_of_lt hdn.1))),
          if_pos ⟨le_of_lt hdn.1, hdn.2⟩]
        ring
      · rw [if_neg (by tauto),
          if_neg (fun h => hup ⟨lt_of_le_of_ne h.1 hi, h.2⟩),
          if_neg (fun h => hdn ⟨lt_of_le_of_ne h.1 hj, h.2⟩)]
        ring
  have per : ∀ i,
      ((if (P.vert i).2 ≤ y ∧ y < (P.vert (i + 1)).2 then (1 : ℝ) else 0) -
        (if (P.vert (i + 1)).2 ≤ y ∧ y < (P.vert i).2 then (1 : ℝ) else 0)) =
      (if y < (P.vert (i + 1)).2 then (1 : ℝ) else 0) -
        (if y < (P.vert i).2 then (1 : ℝ) else 0) := by
    intro i
    by_cases hi : (P.vert i).2 ≤ y <;>
      by_cases hj : (P.vert (i + 1)).2 ≤ y
    · rw [if_neg (fun h => absurd h.2 (not_lt.mpr hj)),
        if_neg (fun h => absurd h.2 (not_lt.mpr hi)),
        if_neg (not_lt.mpr hj), if_neg (not_lt.mpr hi)]
    · rw [if_pos ⟨hi, not_le.mp hj⟩,
        if_neg (fun h => absurd h.1 hj),
        if_pos (not_le.mp hj), if_neg (not_lt.mpr hi)]
    · rw [if_neg (fun h => absurd h.1 hi),
        if_pos ⟨hj, not_le.mp hi⟩,
        if_neg (not_lt.mpr hj), if_pos (not_le.mp hi)]
    · rw [if_neg (fun h => absurd h.1 hi),
        if_neg (fun h => absurd h.1 hj),
        if_pos (not_le.mp hj), if_pos (not_le.mp hi)]
      norm_num
  rw [Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_congr rfl (fun i _ => per i), Finset.sum_sub_distrib]
  have reindex :
      (∑ i, if y < (P.vert (i + 1)).2 then (1 : ℝ) else 0) =
        ∑ i, if y < (P.vert i).2 then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod P.n))
      (fun i => if y < (P.vert i).2 then (1 : ℝ) else 0)
  rw [reindex, sub_self]

lemma integral_Iio_indicator_sub' (a b : ℝ) :
    (∫ x, ((Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x)) = a - b := by
  by_cases h : b ≤ a
  · exact integral_Iio_indicator_sub a b h
  · push Not at h
    rw [show (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) =
      (fun x => -((Set.Iio b).indicator (fun _ => (1 : ℝ)) x -
        (Set.Iio a).indicator (fun _ => (1 : ℝ)) x)) from by funext x; ring,
      MeasureTheory.integral_neg,
      integral_Iio_indicator_sub b a (le_of_lt h)]
    ring

lemma if_lt_eq_indicator (c x : ℝ) :
    (if x < c then (1 : ℝ) else 0) =
      (Set.Iio c).indicator (fun _ => 1) x := by
  rw [Set.indicator_apply]
  simp [Set.mem_Iio]

lemma integrable_Iio_indicator_sub' (a b : ℝ) :
    Integrable (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) := by
  by_cases h : b ≤ a
  · exact integrable_Iio_indicator_sub a b h
  · push Not at h
    rw [show (fun x => (Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio b).indicator (fun _ => (1 : ℝ)) x) =
      (fun x => -((Set.Iio b).indicator (fun _ => (1 : ℝ)) x -
        (Set.Iio a).indicator (fun _ => (1 : ℝ)) x)) from by funext x; ring]
    exact (integrable_Iio_indicator_sub b a (le_of_lt h)).neg

lemma integral_adjusted_term (c : Prop) [Decidable c] (s a r : ℝ) :
    (∫ x, (if c then s * ((Set.Iio a).indicator (fun _ => (1 : ℝ)) x -
      (Set.Iio r).indicator (fun _ => (1 : ℝ)) x) else 0)) =
      (if c then s * (a - r) else 0) := by
  by_cases hc : c
  · simp only [hc, if_true]
    rw [MeasureTheory.integral_const_mul, integral_Iio_indicator_sub']
  · simp only [hc, if_false, MeasureTheory.integral_zero]

lemma winding_eq_adjusted_sum (x y : ℝ) (hy : ∀ i, (P.vert i).2 ≠ y) :
    (P.winding (x, y) : ℝ) = ∑ i,
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
          ((Set.Iio (crossThreshold (P.vert i) (P.vert (i + 1)) y)).indicator
              (fun _ => (1 : ℝ)) x -
            (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x)
      else 0) := by
  rw [winding_real_generic_sum P x y hy, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have key : ∀ i,
      ((if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
            ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
          (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
            (if x < crossThreshold (P.vert i) (P.vert (i + 1)) y then 1 else 0)
        else 0) -
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
            ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
          (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
            ((Set.Iio (crossThreshold (P.vert i) (P.vert (i + 1)) y)).indicator
                (fun _ => (1 : ℝ)) x -
              (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x)
        else 0)) =
      (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x *
        (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
            ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
          (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) else 0) := by
    intro i
    rw [if_lt_eq_indicator]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum,
    sum_sign_eq_zero P y hy, mul_zero]

theorem crossSection_value (y : ℝ) (hy : ∀ i, (P.vert i).2 ≠ y) :
    (∫ x, (P.winding (x, y) : ℝ)) = ∑ i,
      (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
          ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
        (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
          crossThreshold (P.vert i) (P.vert (i + 1)) y
      else 0) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (ZMod P.n)),
      Integrable (fun x =>
        (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
            ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
          (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
            ((Set.Iio (crossThreshold (P.vert i) (P.vert (i + 1)) y)).indicator
                (fun _ => (1 : ℝ)) x -
              (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x)
        else 0)) := by
    intro i _
    by_cases hsp : ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
        ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2)
    · simp only [hsp, if_true]
      exact (integrable_Iio_indicator_sub' _ _).const_mul _
    · simp only [hsp, if_false]
      exact MeasureTheory.integrable_zero _ _ _
  rw [show (fun x => (P.winding (x, y) : ℝ)) = _ from
      funext fun x => winding_eq_adjusted_sum P x y hy,
    MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_adjusted_term]
  simp only [sub_zero]

/-- The full-line integral of an open-interval-restricted function is the
interval integral over that range. -/
lemma integral_Ioo_indicator_eq (f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b) :
    (∫ y, (Set.Ioo a b).indicator f y) = ∫ y in a..b, f y := by
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le h]
  exact (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm

lemma edge_term_indicator_up (a b : ℝ × ℝ) (hlt : a.2 < b.2) :
    (fun y => if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0) =
      (Set.Ioo a.2 b.2).indicator (fun y => crossThreshold a b y) := by
  funext y
  by_cases hy : a.2 < y ∧ y < b.2
  · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr hy)]
    have hspan : (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) := Or.inl hy
    rw [if_pos hspan, if_pos hy.2, one_mul]
  · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Ioo.mp h))]
    have hneg : ¬((a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)) := by
      rintro (h | h)
      · exact hy h
      · linarith [h.1, h.2]
    simp [hneg]

lemma edge_term_indicator_down (a b : ℝ × ℝ) (hgt : b.2 < a.2) :
    (fun y => if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0) =
      (Set.Ioo b.2 a.2).indicator (fun y => -crossThreshold a b y) := by
  funext y
  by_cases hy : b.2 < y ∧ y < a.2
  · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr hy)]
    have hspan : (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) := Or.inr hy
    rw [if_pos hspan, if_neg (not_lt.mpr (le_of_lt hy.1))]
    ring
  · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Ioo.mp h))]
    have hneg : ¬((a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)) := by
      rintro (h | h)
      · linarith [h.1, h.2]
      · exact hy h
    rw [if_neg hneg]

lemma edge_y_integral_up (a b : ℝ × ℝ) (hlt : a.2 < b.2) :
    (∫ y, (if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0)) =
      (b.2 - a.2) * (a.1 + b.1) / 2 := by
  rw [edge_term_indicator_up a b hlt,
    integral_Ioo_indicator_eq _ _ _ (le_of_lt hlt),
    crossThreshold_integral a b (ne_of_lt hlt)]

lemma edge_y_integral_down (a b : ℝ × ℝ) (hgt : b.2 < a.2) :
    (∫ y, (if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0)) =
      (b.2 - a.2) * (a.1 + b.1) / 2 := by
  rw [edge_term_indicator_down a b hgt,
    integral_Ioo_indicator_eq _ _ _ (le_of_lt hgt),
    intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg,
    crossThreshold_integral a b (ne_of_gt hgt)]

lemma edge_term_y_integrable (a b : ℝ × ℝ) :
    Integrable (fun y =>
      if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0) := by
  have hcont : Continuous (fun y => crossThreshold a b y) := by
    simp only [crossThreshold]
    fun_prop
  rcases lt_trichotomy a.2 b.2 with hlt | heq | hgt
  · rw [edge_term_indicator_up a b hlt,
      MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · rw [show (fun y =>
        if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
          (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0) =
        fun _ => (0 : ℝ) from by
      funext y
      rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2])]]
    exact MeasureTheory.integrable_zero _ _ _
  · rw [edge_term_indicator_down a b hgt,
      MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
    exact (hcont.neg.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

lemma edge_y_integral (a b : ℝ × ℝ) :
    (∫ y, (if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
        (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0)) =
      (b.2 - a.2) * (a.1 + b.1) / 2 := by
  rcases lt_trichotomy a.2 b.2 with hlt | heq | hgt
  · exact edge_y_integral_up a b hlt
  · have hfun : (fun y =>
        if (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2) then
          (if y < b.2 then (1 : ℝ) else -1) * crossThreshold a b y else 0) =
        fun _ => (0 : ℝ) := by
      funext y
      rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2])]
    rw [hfun, MeasureTheory.integral_zero, heq]
    ring
  · exact edge_y_integral_down a b hgt

/-- The sum of the per-edge cross-section integrals is the shoelace sum. -/
lemma sum_edge_contrib_eq_shoelace :
    (∑ i, ((P.vert (i + 1)).2 - (P.vert i).2) *
      ((P.vert i).1 + (P.vert (i + 1)).1) / 2) = P.shoelace := by
  have hexp : ∀ i,
      ((P.vert (i + 1)).2 - (P.vert i).2) *
          ((P.vert i).1 + (P.vert (i + 1)).1) / 2 =
        cross (P.vert i) (P.vert (i + 1)) / 2 +
          ((P.vert (i + 1)).1 * (P.vert (i + 1)).2 -
            (P.vert i).1 * (P.vert i).2) / 2 := by
    intro i
    unfold cross
    ring
  have htel :
      (∑ i, ((P.vert (i + 1)).1 * (P.vert (i + 1)).2 -
        (P.vert i).1 * (P.vert i).2)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have reindex :
        (∑ i, (P.vert (i + 1)).1 * (P.vert (i + 1)).2) =
          ∑ i, (P.vert i).1 * (P.vert i).2 :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod P.n))
        (fun i => (P.vert i).1 * (P.vert i).2)
    rw [reindex, sub_self]
  rw [Finset.sum_congr rfl (fun i _ => hexp i),
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    sum_cross_eq_two_shoelace P, htel]
  ring

/-- Vertex heights are finite, so the exceptional cross-section heights are
Lebesgue-null. -/
lemma vertexHeights_finite :
    {y : ℝ | ∃ i, (P.vert i).2 = y}.Finite :=
  Set.finite_range fun i => (P.vert i).2

/-- Green's identity for an arbitrary finite cyclic list of real plane
vertices. No simplicity, lattice, or Jordan hypothesis is used. -/
theorem greens_theorem :
    (∫ q, (P.winding q : ℝ)) = P.shoelace := by
  rw [winding_integral_fubini' P]
  have hae : (fun y => ∫ x, (P.winding (x, y) : ℝ)) =ᵐ[volume]
      (fun y => ∑ i,
        (if ((P.vert i).2 < y ∧ y < (P.vert (i + 1)).2) ∨
            ((P.vert (i + 1)).2 < y ∧ y < (P.vert i).2) then
          (if y < (P.vert (i + 1)).2 then (1 : ℝ) else -1) *
            crossThreshold (P.vert i) (P.vert (i + 1)) y
        else 0)) := by
    have hco : {y : ℝ | ∀ i, (P.vert i).2 ≠ y} ∈ ae volume := by
      rw [mem_ae_iff,
        show {y : ℝ | ∀ i, (P.vert i).2 ≠ y}ᶜ =
            {y : ℝ | ∃ i, (P.vert i).2 = y} from by
          ext y
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not]]
      exact (vertexHeights_finite P).measure_zero volume
    filter_upwards [hco] with y hy
    exact crossSection_value P y hy
  rw [integral_congr_ae hae,
    integral_finsetSum _ (fun i _ => edge_term_y_integrable _ _)]
  exact (Finset.sum_congr rfl (fun i _ =>
      edge_y_integral (P.vert i) (P.vert (i + 1)))).trans
    (sum_edge_contrib_eq_shoelace P)

lemma winding_integral_pos (hshoelace : 0 < P.shoelace) :
    0 < ∫ q, (P.winding q : ℝ) := by
  rw [greens_theorem P]
  exact hshoelace

/-- A directed nonhorizontal edge contributes an exact jump of one from its
negative-cross side to its positive-cross side, provided both points lie
strictly between the endpoint heights. -/
lemma edgeWind_jump_one (a b pL pR : ℝ × ℝ) (hne : a.2 ≠ b.2)
    (hLlo : min a.2 b.2 < pL.2) (hLhi : pL.2 < max a.2 b.2)
    (hRlo : min a.2 b.2 < pR.2) (hRhi : pR.2 < max a.2 b.2)
    (hLcross : 0 < cross (b - a) (pL - a))
    (hRcross : cross (b - a) (pR - a) < 0) :
    edgeWind a b pL - edgeWind a b pR = 1 := by
  rcases lt_or_gt_of_ne hne with hab | hab
  · rw [min_eq_left hab.le] at hLlo hRlo
    rw [max_eq_right hab.le] at hLhi hRhi
    have hL : edgeWind a b pL = 1 := by
      unfold edgeWind
      rw [if_pos ⟨hLlo.le, hLhi, hLcross⟩]
    have hR : edgeWind a b pR = 0 := by
      unfold edgeWind
      rw [if_neg (fun h => absurd h.2.2 (by linarith)),
        if_neg (fun h => absurd h.1 (by linarith))]
    rw [hL, hR]
    ring
  · rw [min_eq_right hab.le] at hLlo hRlo
    rw [max_eq_left hab.le] at hLhi hRhi
    have hL : edgeWind a b pL = 0 := by
      unfold edgeWind
      rw [if_neg (fun h => absurd h.1 (by linarith)),
        if_neg (fun h => absurd h.2.2 (by linarith))]
    have hR : edgeWind a b pR = -1 := by
      unfold edgeWind
      rw [if_neg (fun h => absurd h.2.2 (by linarith)),
        if_pos ⟨hRlo.le, hRhi, hRcross⟩]
    rw [hL, hR]
    ring

/-- Per-edge local constancy away from the two endpoint heights and the
supporting line. -/
lemma edgeWind_eventually_eq (a b q₀ : ℝ × ℝ)
    (h1 : q₀.2 ≠ a.2) (h2 : q₀.2 ≠ b.2)
    (h3 : cross (b - a) (q₀ - a) ≠ 0) :
    ∀ᶠ q in nhds q₀, edgeWind a b q = edgeWind a b q₀ := by
  have hc : Continuous (fun p : ℝ × ℝ => cross (b - a) (p - a)) := by
    unfold cross
    fun_prop
  have hcy : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
  have key : ∀ (f : ℝ × ℝ → ℝ) (c : ℝ), Continuous f → f q₀ ≠ c →
      ∀ᶠ q in nhds q₀,
        (c ≤ f q ↔ c ≤ f q₀) ∧
        (f q < c ↔ f q₀ < c) ∧
        (c < f q ↔ c < f q₀) := by
    intro f c hf hfc
    rcases lt_or_gt_of_ne hfc with hlt | hgt
    · filter_upwards [(hf.tendsto q₀).eventually_lt_const hlt] with q hq
      refine ⟨⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
        first | (exfalso; linarith) | linarith
    · filter_upwards [(hf.tendsto q₀).eventually_const_lt hgt] with q hq
      refine ⟨⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
        first | (exfalso; linarith) | linarith
  filter_upwards [key (fun p => p.2) a.2 hcy h1,
    key (fun p => p.2) b.2 hcy h2,
    key (fun p => cross (b - a) (p - a)) 0 hc h3] with q ha hb hcr
  unfold edgeWind
  simp only [ha.1, hb.2.1, hcr.2.2, hb.1, ha.2.1, hcr.2.1]

lemma crossThreshold_comm (a b : ℝ × ℝ) (y : ℝ) (hne : a.2 ≠ b.2) :
    crossThreshold a b y = crossThreshold b a y := by
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h2 : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr hne
  unfold crossThreshold
  field_simp
  ring

lemma crossThreshold_mem_segment (a b : ℝ × ℝ) (y : ℝ)
    (h1 : a.2 < y) (h2 : y < b.2) :
    (crossThreshold a b y, y) ∈ segment ℝ a b := by
  have hd : (0 : ℝ) < b.2 - a.2 := by linarith
  rw [segment_eq_image]
  refine ⟨(y - a.2) / (b.2 - a.2), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hd]
    linarith
  · have hne : b.2 - a.2 ≠ 0 := ne_of_gt hd
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, crossThreshold]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

lemma crossThreshold_mem_segment_down (a b : ℝ × ℝ) (y : ℝ)
    (h1 : b.2 < y) (h2 : y < a.2) :
    (crossThreshold a b y, y) ∈ segment ℝ a b := by
  rw [crossThreshold_comm a b y (by linarith : a.2 ≠ b.2), segment_symm]
  exact crossThreshold_mem_segment b a y h1 h2

lemma cross_eq_zero_iff_threshold (a b : ℝ × ℝ) (y x : ℝ)
    (hne : b.2 ≠ a.2) :
    cross (b - a) ((x, y) - a) = 0 ↔ x = crossThreshold a b y := by
  have hd : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · intro h
    unfold cross at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    unfold crossThreshold
    field_simp
    linear_combination -h
  · intro h
    rw [h]
    exact cross_crossThreshold a b y hne

lemma crossThreshold_mem_segment_strict (a b : ℝ × ℝ) (y : ℝ)
    (h : (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)) :
    (crossThreshold a b y, y) ∈ segment ℝ a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact crossThreshold_mem_segment a b y h1 h2
  · exact crossThreshold_mem_segment_down a b y h1 h2

/-- Per-edge local constancy at a generic-height point off the closed edge
segment, including the case where the point lies on the supporting line beyond
an endpoint. -/
lemma edgeWind_eventually_eq_of_not_mem_seg (a b q₀ : ℝ × ℝ)
    (hseg : q₀ ∉ segment ℝ a b)
    (h1 : q₀.2 ≠ a.2) (h2 : q₀.2 ≠ b.2) :
    ∀ᶠ q in nhds q₀, edgeWind a b q = edgeWind a b q₀ := by
  by_cases h3 : cross (b - a) (q₀ - a) = 0
  · have hcy : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
    have hmemseg :
        (a.2 < q₀.2 ∧ q₀.2 < b.2) ∨ (b.2 < q₀.2 ∧ q₀.2 < a.2) →
          q₀ ∈ segment ℝ a b := by
      intro hr
      have hne : b.2 ≠ a.2 := by
        rcases hr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> intro h
        · exact absurd h (by linarith)
        · exact absurd h.symm (by linarith)
      have ht := (cross_eq_zero_iff_threshold a b q₀.2 q₀.1 hne).mp h3
      have hmem := crossThreshold_mem_segment_strict a b q₀.2 hr
      rwa [← ht] at hmem
    have hout :
        (a.2 < q₀.2 ∧ b.2 < q₀.2) ∨
          (q₀.2 < a.2 ∧ q₀.2 < b.2) := by
      rcases lt_or_gt_of_ne (Ne.symm h1) with ha | ha
      · rcases lt_or_gt_of_ne (Ne.symm h2) with hb | hb
        · exact Or.inl ⟨ha, hb⟩
        · exact absurd (hmemseg (Or.inl ⟨ha, hb⟩)) hseg
      · rcases lt_or_gt_of_ne (Ne.symm h2) with hb | hb
        · exact absurd (hmemseg (Or.inr ⟨hb, ha⟩)) hseg
        · exact Or.inr ⟨ha, hb⟩
    rcases hout with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · filter_upwards [(hcy.tendsto q₀).eventually_const_lt ha,
        (hcy.tendsto q₀).eventually_const_lt hb] with q hqa hqb
      rw [edgeWind_eq_zero_of_above a b q hqa.le hqb.le,
        edgeWind_eq_zero_of_above a b q₀ ha.le hb.le]
    · filter_upwards [(hcy.tendsto q₀).eventually_lt_const ha,
        (hcy.tendsto q₀).eventually_lt_const hb] with q hqa hqb
      rw [edgeWind_eq_zero_of_below a b q hqa hqb,
        edgeWind_eq_zero_of_below a b q₀ ha hb]
  · exact edgeWind_eventually_eq a b q₀ h1 h2 h3

/-- Winding is locally constant at an off-boundary point whose height differs
from every vertex height. -/
lemma winding_eventually_eq_generic (q₀ : ℝ × ℝ)
    (hb : q₀ ∉ P.boundary)
    (hgen : ∀ i, (P.vert i).2 ≠ q₀.2) :
    ∀ᶠ q in nhds q₀, P.winding q = P.winding q₀ := by
  have hpe : ∀ i ∈ (Finset.univ : Finset (ZMod P.n)),
      ∀ᶠ q in nhds q₀,
        edgeWind (P.vert i) (P.vert (i + 1)) q =
          edgeWind (P.vert i) (P.vert (i + 1)) q₀ := by
    intro i _
    exact edgeWind_eventually_eq_of_not_mem_seg _ _ _
      (fun hmem => hb (Set.mem_iUnion.mpr ⟨i, hmem⟩))
      (hgen i).symm (hgen (i + 1)).symm
  filter_upwards [
    (Finset.eventually_all (I := (Finset.univ : Finset (ZMod P.n)))).mpr hpe
      ] with q hq
  unfold winding
  exact Finset.sum_congr rfl fun i _ => hq i (Finset.mem_univ i)

lemma isLocallyConstant_winding_generic :
    IsLocallyConstant
      (fun q : {q : ℝ × ℝ //
          q ∉ P.boundary ∧ ∀ i, (P.vert i).2 ≠ q.2} =>
        P.winding q.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  have h := winding_eventually_eq_generic P q.1 q.2.1 q.2.2
  have hcont : Continuous
      (Subtype.val :
        {q : ℝ × ℝ // q ∉ P.boundary ∧ ∀ i, (P.vert i).2 ≠ q.2} →
          ℝ × ℝ) :=
    continuous_subtype_val
  exact hcont.continuousAt.eventually h

lemma eventually_lt_crossThreshold (a v q₀ : ℝ × ℝ)
    (hv : v.2 = q₀.2) (hav : a.2 ≠ v.2)
    (hlt : q₀.1 < v.1) :
    ∀ᶠ q in nhds q₀, q.1 < crossThreshold a v q.2 := by
  have hd : v.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hav)
  have hct : Continuous
      (fun p : ℝ × ℝ => crossThreshold a v p.2 - p.1) := by
    unfold crossThreshold
    fun_prop (disch := assumption)
  have hval : crossThreshold a v q₀.2 - q₀.1 = v.1 - q₀.1 := by
    rw [← hv]
    unfold crossThreshold
    field_simp
    ring
  have hpos : 0 < crossThreshold a v q₀.2 - q₀.1 := by
    rw [hval]
    linarith
  filter_upwards [(hct.tendsto q₀).eventually_const_lt hpos] with q hq
  linarith

lemma eventually_crossThreshold_lt (a v q₀ : ℝ × ℝ)
    (hv : v.2 = q₀.2) (hav : a.2 ≠ v.2)
    (hgt : v.1 < q₀.1) :
    ∀ᶠ q in nhds q₀, crossThreshold a v q.2 < q.1 := by
  have hd : v.2 - a.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hav)
  have hct : Continuous
      (fun p : ℝ × ℝ => p.1 - crossThreshold a v p.2) := by
    unfold crossThreshold
    fun_prop (disch := assumption)
  have hval : q₀.1 - crossThreshold a v q₀.2 = q₀.1 - v.1 := by
    rw [← hv]
    unfold crossThreshold
    field_simp
    ring
  have hpos : 0 < q₀.1 - crossThreshold a v q₀.2 := by
    rw [hval]
    linarith
  filter_upwards [(hct.tendsto q₀).eventually_const_lt hpos] with q hq
  linarith

/-- The two transition edges at the endpoints of a horizontal run have
cancelling local jumps when the base point lies on the same horizontal side of
both run endpoints. -/
lemma pairWind_run_eventually_eq (a v w b q₀ : ℝ × ℝ)
    (hv : v.2 = q₀.2) (hw : w.2 = q₀.2)
    (h1 : q₀.2 ≠ a.2) (h2 : q₀.2 ≠ b.2)
    (hnev : q₀.1 ≠ v.1) (hnew : q₀.1 ≠ w.1)
    (hsame : (q₀.1 < v.1) ↔ (q₀.1 < w.1)) :
    ∀ᶠ q in nhds q₀,
      edgeWind a v q + edgeWind w b q =
        edgeWind a v q₀ + edgeWind w b q₀ := by
  have hcy : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
  have hav : a.2 ≠ v.2 := by
    rw [hv]
    exact Ne.symm h1
  have hbw : b.2 ≠ w.2 := by
    rw [hw]
    exact Ne.symm h2
  suffices hsuff : ∃ c : ℤ,
      ∀ᶠ q in nhds q₀, edgeWind a v q + edgeWind w b q = c by
    obtain ⟨c, hc⟩ := hsuff
    have hq₀ := hc.self_of_nhds
    filter_upwards [hc] with q hq
    rw [hq, hq₀]
  rcases lt_or_gt_of_ne hnev with hsidev | hsidev
  · have hsidew : q₀.1 < w.1 := hsame.mp hsidev
    have hAv := eventually_lt_crossThreshold a v q₀ hv hav hsidev
    have hVb : ∀ᶠ q in nhds q₀, q.1 < crossThreshold w b q.2 := by
      filter_upwards [
        eventually_lt_crossThreshold b w q₀ hw hbw hsidew] with q hq
      rwa [crossThreshold_comm b w q.2 hbw] at hq
    rcases lt_or_gt_of_ne h1.symm with haH | haH <;>
      rcases lt_or_gt_of_ne h2.symm with hbH | hbH
    · refine ⟨0, ?_⟩
      filter_upwards [hAv, hVb,
        (hcy.tendsto q₀).eventually_const_lt haH,
        (hcy.tendsto q₀).eventually_const_lt hbH] with q hqA hqB hqa hqb
      rcases le_or_gt q₀.2 q.2 with hle | hlt
      · rw [edgeWind_eq_zero_of_above a v q (by linarith)
            (by rw [hv]; linarith),
          edgeWind_eq_zero_of_above w b q (by rw [hw]; linarith)
            (by linarith)]
        ring
      · have e1 : edgeWind a v q = 1 := by
          rw [edgeWind_eq_one_iff]
          exact ⟨by linarith, by rw [hv]; linarith,
            (cross_pos_iff_lt_threshold a v q.2 q.1
              (by linarith)).mpr hqA⟩
        have e2 : edgeWind w b q = -1 := by
          rw [edgeWind_eq_neg_one_iff]
          exact ⟨by linarith, by rw [hw]; linarith,
            (cross_neg_iff_lt_threshold w b q.2 q.1
              (by rw [hw]; linarith)).mpr hqB⟩
        rw [e1, e2]
        ring
    · refine ⟨1, ?_⟩
      filter_upwards [hAv, hVb,
        (hcy.tendsto q₀).eventually_const_lt haH,
        (hcy.tendsto q₀).eventually_lt_const hbH] with q hqA hqB hqa hqb
      rcases le_or_gt q₀.2 q.2 with hle | hlt
      · rw [edgeWind_eq_zero_of_above a v q (by linarith)
            (by rw [hv]; linarith)]
        have e2 : edgeWind w b q = 1 := by
          rw [edgeWind_eq_one_iff]
          exact ⟨by rw [hw]; linarith, by linarith,
            (cross_pos_iff_lt_threshold w b q.2 q.1
              (by rw [hw]; linarith)).mpr hqB⟩
        rw [e2]
        ring
      · have e1 : edgeWind a v q = 1 := by
          rw [edgeWind_eq_one_iff]
          exact ⟨by linarith, by rw [hv]; linarith,
            (cross_pos_iff_lt_threshold a v q.2 q.1
              (by linarith)).mpr hqA⟩
        rw [edgeWind_eq_zero_of_below w b q
            (by rw [hw]; linarith) (by linarith), e1]
        ring
    · refine ⟨-1, ?_⟩
      filter_upwards [hAv, hVb,
        (hcy.tendsto q₀).eventually_lt_const haH,
        (hcy.tendsto q₀).eventually_const_lt hbH] with q hqA hqB hqa hqb
      rcases le_or_gt q₀.2 q.2 with hle | hlt
      · have e1 : edgeWind a v q = -1 := by
          rw [edgeWind_eq_neg_one_iff]
          exact ⟨by rw [hv]; linarith, by linarith,
            (cross_neg_iff_lt_threshold a v q.2 q.1
              (by rw [hv]; linarith)).mpr hqA⟩
        rw [edgeWind_eq_zero_of_above w b q
            (by rw [hw]; linarith) (by linarith), e1]
        ring
      · rw [edgeWind_eq_zero_of_below a v q
            (by linarith) (by rw [hv]; linarith)]
        have e2 : edgeWind w b q = -1 := by
          rw [edgeWind_eq_neg_one_iff]
          exact ⟨by linarith, by rw [hw]; linarith,
            (cross_neg_iff_lt_threshold w b q.2 q.1
              (by rw [hw]; linarith)).mpr hqB⟩
        rw [e2]
        ring
    · refine ⟨0, ?_⟩
      filter_upwards [hAv, hVb,
        (hcy.tendsto q₀).eventually_lt_const haH,
        (hcy.tendsto q₀).eventually_lt_const hbH] with q hqA hqB hqa hqb
      rcases le_or_gt q₀.2 q.2 with hle | hlt
      · have e1 : edgeWind a v q = -1 := by
          rw [edgeWind_eq_neg_one_iff]
          exact ⟨by rw [hv]; linarith, by linarith,
            (cross_neg_iff_lt_threshold a v q.2 q.1
              (by rw [hv]; linarith)).mpr hqA⟩
        have e2 : edgeWind w b q = 1 := by
          rw [edgeWind_eq_one_iff]
          exact ⟨by rw [hw]; linarith, by linarith,
            (cross_pos_iff_lt_threshold w b q.2 q.1
              (by rw [hw]; linarith)).mpr hqB⟩
        rw [e1, e2]
        ring
      · rw [edgeWind_eq_zero_of_below a v q
            (by linarith) (by rw [hv]; linarith),
          edgeWind_eq_zero_of_below w b q
            (by rw [hw]; linarith) (by linarith)]
        ring
  · have hsidew : w.1 < q₀.1 := by
      rcases lt_or_gt_of_ne hnew with h | h
      · exact absurd (hsame.mpr h) (by linarith)
      · exact h
    have hAv := eventually_crossThreshold_lt a v q₀ hv hav hsidev
    have hVb : ∀ᶠ q in nhds q₀, crossThreshold w b q.2 < q.1 := by
      filter_upwards [
        eventually_crossThreshold_lt b w q₀ hw hbw hsidew] with q hq
      rwa [crossThreshold_comm b w q.2 hbw] at hq
    refine ⟨0, ?_⟩
    filter_upwards [hAv, hVb] with q hqA hqB
    have e1 : edgeWind a v q = 0 := by
      rw [edgeWind]
      split_ifs with c1 c2
      · exact absurd
          ((cross_pos_iff_lt_threshold a v q.2 q.1
            (by linarith [c1.1, c1.2.1])).mp c1.2.2) (by linarith)
      · exact absurd
          ((cross_neg_iff_lt_threshold a v q.2 q.1
            (by linarith [c2.1, c2.2.1])).mp c2.2.2) (by linarith)
      · rfl
    have e2 : edgeWind w b q = 0 := by
      rw [edgeWind]
      split_ifs with c1 c2
      · exact absurd
          ((cross_pos_iff_lt_threshold w b q.2 q.1
            (by linarith [c1.1, c1.2.1])).mp c1.2.2) (by linarith)
      · exact absurd
          ((cross_neg_iff_lt_threshold w b q.2 q.1
            (by linarith [c2.1, c2.2.1])).mp c2.2.2) (by linarith)
      · rfl
    rw [e1, e2]
    ring

lemma pairWind_eventually_eq (a v b q₀ : ℝ × ℝ)
    (hv : v.2 = q₀.2)
    (h1 : q₀.2 ≠ a.2) (h2 : q₀.2 ≠ b.2)
    (hne : q₀.1 ≠ v.1) :
    ∀ᶠ q in nhds q₀,
      edgeWind a v q + edgeWind v b q =
        edgeWind a v q₀ + edgeWind v b q₀ :=
  pairWind_run_eventually_eq a v v b q₀ hv hv h1 h2 hne hne Iff.rfl

lemma same_side_of_not_mem_horizontal_seg (c d q₀ : ℝ × ℝ)
    (hc : c.2 = q₀.2) (hd : d.2 = q₀.2)
    (hseg : q₀ ∉ segment ℝ c d) :
    (q₀.1 < c.1 ↔ q₀.1 < d.1) := by
  have hxmem : q₀.1 ∈ segment ℝ c.1 d.1 → q₀ ∈ segment ℝ c d := by
    rw [segment_eq_image, segment_eq_image]
    rintro ⟨t, ht, hxt⟩
    refine ⟨t, ht, ?_⟩
    apply Prod.ext
    · simpa using hxt
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hc, hd]
      ring
  by_contra hcon
  apply hseg
  apply hxmem
  rw [segment_eq_uIcc, Set.mem_uIcc]
  by_cases hd1 : q₀.1 < d.1
  · have hc1 : ¬ q₀.1 < c.1 :=
      fun h => hcon ⟨fun _ => hd1, fun _ => h⟩
    left
    exact ⟨le_of_not_gt hc1, le_of_lt hd1⟩
  · have hc1 : q₀.1 < c.1 := by
      by_contra h
      exact hcon ⟨fun hh => absurd hh h, fun hh => absurd hh hd1⟩
    right
    exact ⟨le_of_not_gt hd1, le_of_lt hc1⟩

lemma same_side_chain (q₀ : ℝ × ℝ) (j : ZMod P.n)
    (H : ℝ) (hH : q₀.2 = H) :
    ∀ m : ℕ,
      (∀ k : ℕ, k ≤ m → (P.vert (j + (k : ZMod P.n))).2 = H) →
      (∀ k : ℕ, k < m →
        q₀ ∉ segment ℝ (P.vert (j + (k : ZMod P.n)))
          (P.vert (j + (k : ZMod P.n) + 1))) →
      (q₀.1 < (P.vert j).1 ↔
        q₀.1 < (P.vert (j + (m : ZMod P.n))).1) := by
  intro m
  induction m with
  | zero =>
      intro _ _
      simp
  | succ p ih =>
      intro hheight hseg
      have hstep :
          (q₀.1 < (P.vert (j + (p : ZMod P.n))).1 ↔
            q₀.1 < (P.vert (j + (p : ZMod P.n) + 1)).1) := by
        apply same_side_of_not_mem_horizontal_seg
        · rw [hheight p (Nat.le_succ p), hH]
        · have he :
              j + (p : ZMod P.n) + 1 =
                j + ((p + 1 : ℕ) : ZMod P.n) := by
            push_cast
            ring
          rw [he, hheight (p + 1) (le_refl _), hH]
        · exact hseg p (Nat.lt_succ_self p)
      have hih := ih
        (fun k hk => hheight k (Nat.le_succ_of_le hk))
        (fun k hk => hseg k (Nat.lt_succ_of_lt hk))
      have hcast :
          j + ((p + 1 : ℕ) : ZMod P.n) =
            j + (p : ZMod P.n) + 1 := by
        push_cast
        ring
      rw [hcast]
      exact hih.trans hstep

/-- Winding is locally constant at every point off the polygonal boundary,
including points at the height of a horizontal run. -/
lemma winding_eventually_eq_full (q₀ : ℝ × ℝ)
    (hb : q₀ ∉ P.boundary) :
    ∀ᶠ q in nhds q₀, P.winding q = P.winding q₀ := by
  classical
  set H := q₀.2 with hH
  set bad : ZMod P.n → Prop := fun k => (P.vert k).2 = H with hbad
  have hsegq : ∀ i,
      q₀ ∉ segment ℝ (P.vert i) (P.vert (i + 1)) :=
    fun i hmem => hb (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  have hxne : ∀ k, bad k → q₀.1 ≠ (P.vert k).1 := by
    intro k hk hxe
    have hq₀v : q₀ = P.vert k := Prod.ext hxe (by rw [hk])
    refine hb (Set.mem_iUnion.mpr ⟨k - 1, ?_⟩)
    rw [hq₀v]
    show P.vert k ∈ segment ℝ (P.vert (k - 1))
      (P.vert (k - 1 + 1))
    rw [sub_add_cancel]
    exact right_mem_segment ℝ _ _
  by_cases hallbad : ∀ k, bad k
  · have hzero : ∀ q : ℝ × ℝ, P.winding q = 0 := by
      intro q
      unfold winding
      exact Finset.sum_eq_zero fun i _ =>
        edgeWind_eq_zero_of_eq_height _ _ _
          (by rw [hallbad i, hallbad (i + 1)])
    filter_upwards with q
    rw [hzero q, hzero q₀]
  · push Not at hallbad
    obtain ⟨k₀, hk₀⟩ := hallbad
    have hexF : ∀ j : ZMod P.n,
        ∃ m : ℕ, ¬ bad (j + (m : ZMod P.n)) := by
      intro j
      refine ⟨(k₀ - j).val, ?_⟩
      rw [ZMod.natCast_val, ZMod.cast_id]
      simpa using hk₀
    have hexB : ∀ j : ZMod P.n,
        ∃ s : ℕ, ¬ bad (j - (s : ZMod P.n)) := by
      intro j
      refine ⟨(j - k₀).val, ?_⟩
      rw [ZMod.natCast_val, ZMod.cast_id]
      simpa using hk₀
    set fwd : ZMod P.n → ℕ := fun j => Nat.find (hexF j) with hfwd
    set bwd : ZMod P.n → ℕ := fun j => Nat.find (hexB j) with hbwd
    have hfwd_spec : ∀ j,
        ¬ bad (j + ((fwd j : ℕ) : ZMod P.n)) :=
      fun j => Nat.find_spec (hexF j)
    have hfwd_min : ∀ j, ∀ k : ℕ, k < fwd j →
        bad (j + (k : ZMod P.n)) := by
      intro j k hk
      by_contra hc
      exact Nat.find_min (hexF j) hk hc
    have hbwd_spec : ∀ j,
        ¬ bad (j - ((bwd j : ℕ) : ZMod P.n)) :=
      fun j => Nat.find_spec (hexB j)
    have hbwd_min : ∀ j, ∀ k : ℕ, k < bwd j →
        bad (j - (k : ZMod P.n)) := by
      intro j k hk
      by_contra hc
      exact Nat.find_min (hexB j) hk hc
    set f : ZMod P.n → ℝ × ℝ → ℤ :=
      fun i q => edgeWind (P.vert i) (P.vert (i + 1)) q with hf
    set tFwd : ZMod P.n → Prop :=
      fun i => ¬ bad i ∧ bad (i + 1) with htFwd
    set tBwd : ZMod P.n → Prop :=
      fun i => bad i ∧ ¬ bad (i + 1) with htBwd
    set g : ZMod P.n → ZMod P.n := fun i =>
      if tFwd i then i + ((fwd (i + 1) : ℕ) : ZMod P.n)
      else if tBwd i then i - ((bwd i : ℕ) : ZMod P.n)
      else i with hg
    have hpair : ∀ᶠ q in nhds q₀,
        ∀ i ∈ (Finset.univ : Finset (ZMod P.n)),
          f i q + f (g i) q = f i q₀ + f (g i) q₀ := by
      refine (Finset.eventually_all
        (I := (Finset.univ : Finset (ZMod P.n)))).mpr (fun i _ => ?_)
      by_cases hTF : tFwd i
      · have hbi : ¬ bad i := hTF.1
        have hbi1 : bad (i + 1) := hTF.2
        have hgi :
            g i = i + ((fwd (i + 1) : ℕ) : ZMod P.n) := by
          rw [hg]
          simp only [if_pos hTF]
        set F := fwd (i + 1) with hF
        have hF1 : 1 ≤ F := by
          rw [Nat.one_le_iff_ne_zero]
          intro h
          have hs := hfwd_spec (i + 1)
          rw [← hF, h] at hs
          simp only [Nat.cast_zero, add_zero] at hs
          exact hs hbi1
        have hlast_bad : bad (i + (F : ZMod P.n)) := by
          have hb' := hfwd_min (i + 1) (F - 1) (by omega)
          have he :
              (i + 1) + (((F - 1 : ℕ)) : ZMod P.n) =
                i + (F : ZMod P.n) := by
            rw [Nat.cast_sub hF1]
            push_cast
            ring
          rwa [he] at hb'
        have hnext_nbad : ¬ bad (i + (F : ZMod P.n) + 1) := by
          have hs := hfwd_spec (i + 1)
          have he :
              (i + 1) + ((F : ℕ) : ZMod P.n) =
                i + (F : ZMod P.n) + 1 := by
            ring
          rw [← hF, he] at hs
          exact hs
        have hsame :
            (q₀.1 < (P.vert (i + 1)).1 ↔
              q₀.1 < (P.vert (i + (F : ZMod P.n))).1) := by
          have hchain := same_side_chain P q₀ (i + 1) H hH.symm (F - 1)
            (fun k hk => hfwd_min (i + 1) k (by omega))
            (fun k hk => hsegq (i + 1 + (k : ZMod P.n)))
          have he :
              (i + 1) + (((F - 1 : ℕ)) : ZMod P.n) =
                i + (F : ZMod P.n) := by
            rw [Nat.cast_sub hF1]
            push_cast
            ring
          rwa [he] at hchain
        have hpe := pairWind_run_eventually_eq
          (P.vert i) (P.vert (i + 1))
          (P.vert (i + (F : ZMod P.n)))
          (P.vert (i + (F : ZMod P.n) + 1)) q₀
          hbi1 hlast_bad
          (fun h => hbi h.symm) (fun h => hnext_nbad h.symm)
          (hxne (i + 1) hbi1)
          (hxne (i + (F : ZMod P.n)) hlast_bad) hsame
        filter_upwards [hpe] with q hq
        rw [hgi, hf]
        exact hq
      · by_cases hTB : tBwd i
        · have hbi : bad i := hTB.1
          have hbi1 : ¬ bad (i + 1) := hTB.2
          have hgi :
              g i = i - ((bwd i : ℕ) : ZMod P.n) := by
            rw [hg]
            simp only [if_neg hTF, if_pos hTB]
          set B := bwd i with hB
          have hB1 : 1 ≤ B := by
            rw [Nat.one_le_iff_ne_zero]
            intro h
            have hs := hbwd_spec i
            rw [← hB, h] at hs
            simp only [Nat.cast_zero, sub_zero] at hs
            exact hs hbi
          have hentry_nbad : ¬ bad (i - (B : ZMod P.n)) :=
            hbwd_spec i
          have hentry_bad1 : bad (i - (B : ZMod P.n) + 1) := by
            have hb' := hbwd_min i (B - 1) (by omega)
            have he :
                i - ((B - 1 : ℕ) : ZMod P.n) =
                  i - (B : ZMod P.n) + 1 := by
              rw [Nat.cast_sub hB1]
              push_cast
              ring
            rwa [he] at hb'
          have hsame :
              (q₀.1 < (P.vert (i - (B : ZMod P.n) + 1)).1 ↔
                q₀.1 < (P.vert i).1) := by
            have hchain := same_side_chain P q₀
              (i - (B : ZMod P.n) + 1) H hH.symm (B - 1)
              (fun k hk => by
                have hbadk := hbwd_min i (B - 1 - k) (by omega)
                have he :
                    (i - (B : ZMod P.n) + 1) + (k : ZMod P.n) =
                      i - ((B - 1 - k : ℕ) : ZMod P.n) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]
                  push_cast
                  ring
                rw [he]
                exact hbadk)
              (fun k hk =>
                hsegq (i - (B : ZMod P.n) + 1 + (k : ZMod P.n)))
            have he :
                (i - (B : ZMod P.n) + 1) +
                    (((B - 1 : ℕ)) : ZMod P.n) = i := by
              rw [Nat.cast_sub hB1]
              push_cast
              ring
            rwa [he] at hchain
          have hpe := pairWind_run_eventually_eq
            (P.vert (i - (B : ZMod P.n)))
            (P.vert (i - (B : ZMod P.n) + 1))
            (P.vert i) (P.vert (i + 1)) q₀
            hentry_bad1 hbi
            (fun h => hentry_nbad h.symm)
            (fun h => hbi1 h.symm)
            (hxne _ hentry_bad1) (hxne i hbi) hsame
          filter_upwards [hpe] with q hq
          have hgf :
              f (g i) q =
                edgeWind (P.vert (i - (B : ZMod P.n)))
                  (P.vert (i - (B : ZMod P.n) + 1)) q := by
            rw [hgi, hf]
          have hgf₀ :
              f (g i) q₀ =
                edgeWind (P.vert (i - (B : ZMod P.n)))
                  (P.vert (i - (B : ZMod P.n) + 1)) q₀ := by
            rw [hgi, hf]
          rw [hgf, hgf₀, hf]
          simp only
          linarith [hq]
        · have hgi : g i = i := by
            rw [hg]
            simp only [if_neg hTF, if_neg hTB]
          rw [hgi]
          by_cases hbi : bad i
          · have hbi1 : bad (i + 1) := by
              by_contra hc
              exact hTB ⟨hbi, hc⟩
            filter_upwards with q
            rw [hf]
            simp only
            rw [edgeWind_eq_zero_of_eq_height _ _ q
                  (by rw [hbi, hbi1]),
              edgeWind_eq_zero_of_eq_height _ _ q₀
                  (by rw [hbi, hbi1])]
          · have hbi1 : ¬ bad (i + 1) := by
              by_contra hc
              exact hTF ⟨hbi, hc⟩
            have hev := edgeWind_eventually_eq_of_not_mem_seg
              (P.vert i) (P.vert (i + 1)) q₀ (hsegq i)
              (fun h => hbi (by rw [hbad]; exact h.symm))
              (fun h => hbi1 (by rw [hbad]; exact h.symm))
            filter_upwards [hev] with q hq
            rw [hf]
            simp only
            rw [hq]
    have hinv : ∀ a : ZMod P.n, g (g a) = a := by
      intro a
      by_cases hTF : tFwd a
      · have hbi : ¬ bad a := hTF.1
        have hbi1 : bad (a + 1) := hTF.2
        set F := fwd (a + 1) with hFdef
        have hga : g a = a + (F : ZMod P.n) := by
          rw [hg]
          simp only [if_pos hTF, ← hFdef]
        have hF1 : 1 ≤ F := by
          rw [Nat.one_le_iff_ne_zero]
          intro h
          have hs := hfwd_spec (a + 1)
          rw [← hFdef, h] at hs
          simp only [Nat.cast_zero, add_zero] at hs
          exact hs hbi1
        have hlast_bad : bad (a + (F : ZMod P.n)) := by
          have hb' := hfwd_min (a + 1) (F - 1) (by omega)
          have he :
              (a + 1) + (((F - 1 : ℕ)) : ZMod P.n) =
                a + (F : ZMod P.n) := by
            rw [Nat.cast_sub hF1]
            push_cast
            ring
          rwa [he] at hb'
        have hnext_nbad : ¬ bad (a + (F : ZMod P.n) + 1) := by
          have hs := hfwd_spec (a + 1)
          have he :
              (a + 1) + ((F : ℕ) : ZMod P.n) =
                a + (F : ZMod P.n) + 1 := by
            ring
          rw [← hFdef, he] at hs
          exact hs
        have hTFga : ¬ tFwd (a + (F : ZMod P.n)) :=
          fun h => hnext_nbad h.2
        have hTBga : tBwd (a + (F : ZMod P.n)) :=
          ⟨hlast_bad, hnext_nbad⟩
        have hbwdF : bwd (a + (F : ZMod P.n)) = F := by
          rw [hbwd, Nat.find_eq_iff]
          refine ⟨?_, ?_⟩
          · have he :
                a + (F : ZMod P.n) - (F : ZMod P.n) = a := by
              ring
            rw [he]
            exact hbi
          · intro s hs hns
            have hb' := hfwd_min (a + 1) (F - 1 - s) (by omega)
            have he :
                (a + 1) + ((F - 1 - s : ℕ) : ZMod P.n) =
                  a + (F : ZMod P.n) - (s : ZMod P.n) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hF1]
              push_cast
              ring
            rw [he] at hb'
            exact hns hb'
        rw [hga, hg]
        simp only [if_neg hTFga, if_pos hTBga, hbwdF]
        ring
      · by_cases hTB : tBwd a
        · have hbi : bad a := hTB.1
          have hbi1 : ¬ bad (a + 1) := hTB.2
          set B := bwd a with hBdef
          have hga : g a = a - (B : ZMod P.n) := by
            rw [hg]
            simp only [if_neg hTF, if_pos hTB, ← hBdef]
          have hB1 : 1 ≤ B := by
            rw [Nat.one_le_iff_ne_zero]
            intro h
            have hs := hbwd_spec a
            rw [← hBdef, h] at hs
            simp only [Nat.cast_zero, sub_zero] at hs
            exact hs hbi
          have hentry_nbad : ¬ bad (a - (B : ZMod P.n)) :=
            hbwd_spec a
          have hentry_bad1 : bad (a - (B : ZMod P.n) + 1) := by
            have hb' := hbwd_min a (B - 1) (by omega)
            have he :
                a - ((B - 1 : ℕ) : ZMod P.n) =
                  a - (B : ZMod P.n) + 1 := by
              rw [Nat.cast_sub hB1]
              push_cast
              ring
            rwa [he] at hb'
          have hTFga : tFwd (a - (B : ZMod P.n)) :=
            ⟨hentry_nbad, hentry_bad1⟩
          have hfwdB : fwd (a - (B : ZMod P.n) + 1) = B := by
            rw [hfwd, Nat.find_eq_iff]
            refine ⟨?_, ?_⟩
            · have he :
                  a - (B : ZMod P.n) + 1 + (B : ZMod P.n) =
                    a + 1 := by
                ring
              rw [he]
              exact hbi1
            · intro s hs hns
              have hb' := hbwd_min a (B - 1 - s) (by omega)
              have he :
                  a - ((B - 1 - s : ℕ) : ZMod P.n) =
                    a - (B : ZMod P.n) + 1 +
                      (s : ZMod P.n) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]
                push_cast
                ring
              rw [he] at hb'
              exact hns hb'
          rw [hga, hg]
          simp only [if_pos hTFga, hfwdB]
          ring
        · rw [hg]
          simp only [if_neg hTF, if_neg hTB]
    filter_upwards [hpair] with q hq
    have hsum : (∑ i, (f i q - f i q₀)) = 0 := by
      refine Finset.sum_involution (fun i _ => g i)
        (fun i _ => ?_) (fun i _ hne => ?_)
        (fun i _ => Finset.mem_univ _) (fun i _ => ?_)
      · have hp := hq i (Finset.mem_univ i)
        linarith [hp]
      · intro hgi
        have hp := hq i (Finset.mem_univ i)
        rw [hgi] at hp
        apply hne
        linarith [hp]
      · exact hinv i
    have hwd :
        P.winding q - P.winding q₀ =
          ∑ i, (f i q - f i q₀) := by
      unfold winding
      rw [← Finset.sum_sub_distrib]
    linarith [hwd, hsum]

lemma isLocallyConstant_winding :
    IsLocallyConstant
      (fun q : {q : ℝ × ℝ // q ∉ P.boundary} =>
        P.winding q.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  have h := winding_eventually_eq_full P q.1 q.2
  have hcont : Continuous
      (Subtype.val : {q : ℝ × ℝ // q ∉ P.boundary} → ℝ × ℝ) :=
    continuous_subtype_val
  exact hcont.continuousAt.eventually h

lemma isOpen_compl_boundary : IsOpen P.boundaryᶜ :=
  (boundary_isClosed P).isOpen_compl

/-- Winding takes one value on every preconnected subset of the boundary
complement. -/
lemma winding_const_of_isPreconnected {s : Set (ℝ × ℝ)}
    (hs : s ⊆ P.boundaryᶜ) (hpre : IsPreconnected s)
    {p q : ℝ × ℝ} (hp : p ∈ s) (hq : q ∈ s) :
    P.winding p = P.winding q := by
  have hloc := isLocallyConstant_winding P
  have hopen : IsOpenMap
      (Subtype.val : {q : ℝ × ℝ // q ∉ P.boundary} → ℝ × ℝ) :=
    (isOpen_compl_boundary P).isOpenEmbedding_subtypeVal.isOpenMap
  have hrange : s ⊆ Set.range
      (Subtype.val : {q : ℝ × ℝ // q ∉ P.boundary} → ℝ × ℝ) := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hsub : IsPreconnected
      ((Subtype.val :
        {q : ℝ × ℝ // q ∉ P.boundary} → ℝ × ℝ) ⁻¹' s) :=
    hpre.preimage_of_isOpenMap Subtype.val_injective hopen hrange
  exact hloc.apply_eq_of_isPreconnected hsub
    (x := ⟨p, hs hp⟩) (y := ⟨q, hs hq⟩) hp hq

lemma winding_const_on_connectedComponentIn {q : ℝ × ℝ}
    (hq : q ∈ P.boundaryᶜ) {p : ℝ × ℝ}
    (hp : p ∈ connectedComponentIn P.boundaryᶜ q) :
    P.winding p = P.winding q :=
  winding_const_of_isPreconnected P (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn hp (mem_connectedComponentIn hq)

lemma winding_sub_edge_eventually_eq_full (q₀ : ℝ × ℝ) (e : ZMod P.n)
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j)
    (h1e : (P.vert e).2 ≠ q₀.2)
    (h2e : (P.vert (e + 1)).2 ≠ q₀.2) :
    ∀ᶠ q in nhds q₀, P.winding q - edgeWind (P.vert e) (P.vert (e + 1)) q
      = P.winding q₀ - edgeWind (P.vert e) (P.vert (e + 1)) q₀ := by
  classical
  set H := q₀.2 with hH
  set bad : ZMod P.n → Prop := fun k => (P.vert k).2 = H with hbad
  have hnbe : ¬ bad e := fun h => h1e (by rw [hH]; exact h)
  have hnbe1 : ¬ bad (e + 1) := fun h => h2e (by rw [hH]; exact h)
  have hsegq : ∀ i, i ≠ e → q₀ ∉ segment ℝ (P.vert i) (P.vert (i + 1)) :=
    fun i hi => hoff i hi
  have hsegqb : ∀ i, bad i → q₀ ∉ segment ℝ (P.vert i) (P.vert (i + 1)) := by
    intro i hi
    exact hsegq i (fun h => hnbe (h ▸ hi))
  have hxne : ∀ k, bad k → q₀.1 ≠ (P.vert k).1 := by
    intro k hk hxe
    have hq₀v : q₀ = P.vert k := Prod.ext hxe (by rw [hk])
    have hkne : k - 1 ≠ e := by
      intro h
      have hk' : k = e + 1 := by rw [← h, sub_add_cancel]
      apply h2e; rw [← hk', hk]
    refine hsegq (k - 1) hkne ?_
    rw [hq₀v]
    show P.vert k ∈ segment ℝ (P.vert (k - 1)) (P.vert (k - 1 + 1))
    rw [sub_add_cancel]; exact right_mem_segment ℝ _ _
  obtain ⟨k₀, hk₀⟩ : ∃ k, ¬ bad k := ⟨e, hnbe⟩
  have hexF : ∀ j : ZMod P.n, ∃ m : ℕ, ¬ bad (j + (m : ZMod P.n)) := by
    intro j
    refine ⟨(k₀ - j).val, ?_⟩
    rw [ZMod.natCast_val, ZMod.cast_id]; simpa using hk₀
  have hexB : ∀ j : ZMod P.n, ∃ s : ℕ, ¬ bad (j - (s : ZMod P.n)) := by
    intro j
    refine ⟨(j - k₀).val, ?_⟩
    rw [ZMod.natCast_val, ZMod.cast_id]; simpa using hk₀
  set fwd : ZMod P.n → ℕ := fun j => Nat.find (hexF j) with hfwd
  set bwd : ZMod P.n → ℕ := fun j => Nat.find (hexB j) with hbwd
  have hfwd_spec : ∀ j, ¬ bad (j + ((fwd j : ℕ) : ZMod P.n)) := fun j => Nat.find_spec (hexF j)
  have hfwd_min : ∀ j, ∀ k : ℕ, k < fwd j → bad (j + (k : ZMod P.n)) := by
    intro j k hk; by_contra hc; exact Nat.find_min (hexF j) hk hc
  have hbwd_spec : ∀ j, ¬ bad (j - ((bwd j : ℕ) : ZMod P.n)) := fun j => Nat.find_spec (hexB j)
  have hbwd_min : ∀ j, ∀ k : ℕ, k < bwd j → bad (j - (k : ZMod P.n)) := by
    intro j k hk; by_contra hc; exact Nat.find_min (hexB j) hk hc
  set f : ZMod P.n → ℝ × ℝ → ℤ :=
    fun i q => edgeWind (P.vert i) (P.vert (i + 1)) q with hf
  set tFwd : ZMod P.n → Prop := fun i => ¬ bad i ∧ bad (i + 1) with htFwd
  set tBwd : ZMod P.n → Prop := fun i => bad i ∧ ¬ bad (i + 1) with htBwd
  set g : ZMod P.n → ZMod P.n := fun i =>
    if tFwd i then i + ((fwd (i + 1) : ℕ) : ZMod P.n)
    else if tBwd i then i - ((bwd i : ℕ) : ZMod P.n)
    else i with hg
  have hpair : ∀ᶠ q in nhds q₀, ∀ i ∈ Finset.univ.erase e,
      f i q + f (g i) q = f i q₀ + f (g i) q₀ := by
    refine (Finset.eventually_all (I := Finset.univ.erase e)).mpr (fun i hi => ?_)
    have hie : i ≠ e := Finset.ne_of_mem_erase hi
    by_cases hTF : tFwd i
    · have hbi : ¬ bad i := hTF.1
      have hbi1 : bad (i + 1) := hTF.2
      have hgi : g i = i + ((fwd (i + 1) : ℕ) : ZMod P.n) := by rw [hg]; simp only [if_pos hTF]
      set F := fwd (i + 1) with hF
      have hF1 : 1 ≤ F := by
        rw [Nat.one_le_iff_ne_zero]; intro h
        have hs := hfwd_spec (i + 1); rw [← hF, h] at hs
        simp only [Nat.cast_zero, add_zero] at hs; exact hs hbi1
      have hlast_bad : bad (i + (F : ZMod P.n)) := by
        have hb := hfwd_min (i + 1) (F - 1) (by omega)
        have he : (i + 1) + (((F - 1 : ℕ)) : ZMod P.n) = i + (F : ZMod P.n) := by
          rw [Nat.cast_sub hF1]; push_cast; ring
        rwa [he] at hb
      have hnext_nbad : ¬ bad (i + (F : ZMod P.n) + 1) := by
        have hs := hfwd_spec (i + 1)
        have he : (i + 1) + ((F : ℕ) : ZMod P.n) = i + (F : ZMod P.n) + 1 := by ring
        rw [← hF, he] at hs; exact hs
      have hsame : (q₀.1 < (P.vert (i + 1)).1 ↔
          q₀.1 < (P.vert (i + (F : ZMod P.n))).1) := by
        have hchain := same_side_chain P q₀ (i + 1) H hH.symm (F - 1)
          (fun k hk => hfwd_min (i + 1) k (by omega))
          (fun k hk => hsegqb (i + 1 + (k : ZMod P.n)) (hfwd_min (i + 1) k (by omega)))
        have he : (i + 1) + (((F - 1 : ℕ)) : ZMod P.n) = i + (F : ZMod P.n) := by
          rw [Nat.cast_sub hF1]; push_cast; ring
        rwa [he] at hchain
      have hpe := pairWind_run_eventually_eq (P.vert i) (P.vert (i + 1))
        (P.vert (i + (F : ZMod P.n))) (P.vert (i + (F : ZMod P.n) + 1)) q₀
        hbi1 hlast_bad (fun h => hbi h.symm) (fun h => hnext_nbad h.symm)
        (hxne (i + 1) hbi1) (hxne (i + (F : ZMod P.n)) hlast_bad) hsame
      filter_upwards [hpe] with q hq
      rw [hgi, hf]; exact hq
    · by_cases hTB : tBwd i
      · have hbi : bad i := hTB.1
        have hbi1 : ¬ bad (i + 1) := hTB.2
        have hgi : g i = i - ((bwd i : ℕ) : ZMod P.n) := by
          rw [hg]; simp only [if_neg hTF, if_pos hTB]
        set B := bwd i with hB
        have hB1 : 1 ≤ B := by
          rw [Nat.one_le_iff_ne_zero]; intro h
          have hs := hbwd_spec i; rw [← hB, h] at hs
          simp only [Nat.cast_zero, sub_zero] at hs; exact hs hbi
        have hentry_nbad : ¬ bad (i - (B : ZMod P.n)) := hbwd_spec i
        have hentry_bad1 : bad (i - (B : ZMod P.n) + 1) := by
          have hb := hbwd_min i (B - 1) (by omega)
          have he : i - ((B - 1 : ℕ) : ZMod P.n) = i - (B : ZMod P.n) + 1 := by
            rw [Nat.cast_sub hB1]; push_cast; ring
          rwa [he] at hb
        have hsame : (q₀.1 < (P.vert (i - (B : ZMod P.n) + 1)).1 ↔
            q₀.1 < (P.vert i).1) := by
          have hchain := same_side_chain P q₀ (i - (B : ZMod P.n) + 1) H hH.symm (B - 1)
            (fun k hk => by
              have hbadk := hbwd_min i (B - 1 - k) (by omega)
              have he : (i - (B : ZMod P.n) + 1) + (k : ZMod P.n)
                  = i - ((B - 1 - k : ℕ) : ZMod P.n) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]; push_cast; ring
              rw [he]; exact hbadk)
            (fun k hk => hsegqb (i - (B : ZMod P.n) + 1 + (k : ZMod P.n)) (by
              have hbadk := hbwd_min i (B - 1 - k) (by omega)
              have he : (i - (B : ZMod P.n) + 1) + (k : ZMod P.n)
                  = i - ((B - 1 - k : ℕ) : ZMod P.n) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]; push_cast; ring
              rw [he]; exact hbadk))
          have he : (i - (B : ZMod P.n) + 1) + (((B - 1 : ℕ)) : ZMod P.n) = i := by
            rw [Nat.cast_sub hB1]; push_cast; ring
          rwa [he] at hchain
        have hpe := pairWind_run_eventually_eq (P.vert (i - (B : ZMod P.n)))
          (P.vert (i - (B : ZMod P.n) + 1)) (P.vert i)
          (P.vert (i + 1)) q₀
          hentry_bad1 hbi (fun h => hentry_nbad h.symm) (fun h => hbi1 h.symm)
          (hxne _ hentry_bad1) (hxne i hbi) hsame
        filter_upwards [hpe] with q hq
        have hgf : f (g i) q = edgeWind (P.vert (i - (B : ZMod P.n)))
            (P.vert (i - (B : ZMod P.n) + 1)) q := by
          rw [hgi, hf]
        have hgf₀ : f (g i) q₀ = edgeWind (P.vert (i - (B : ZMod P.n)))
            (P.vert (i - (B : ZMod P.n) + 1)) q₀ := by
          rw [hgi, hf]
        rw [hgf, hgf₀, hf]; simp only; linarith [hq]
      · have hgi : g i = i := by rw [hg]; simp only [if_neg hTF, if_neg hTB]
        rw [hgi]
        by_cases hbi : bad i
        · have hbi1 : bad (i + 1) := by
            by_contra hc; exact hTB ⟨hbi, hc⟩
          filter_upwards with q
          rw [hf]; simp only
          rw [edgeWind_eq_zero_of_eq_height _ _ q (by rw [hbi, hbi1]),
            edgeWind_eq_zero_of_eq_height _ _ q₀ (by rw [hbi, hbi1])]
        · have hbi1 : ¬ bad (i + 1) := by
            by_contra hc; exact hTF ⟨hbi, hc⟩
          have hev := edgeWind_eventually_eq_of_not_mem_seg
            (P.vert i) (P.vert (i + 1)) q₀ (hsegq i hie)
            (fun h => hbi (by rw [hbad]; exact h.symm))
            (fun h => hbi1 (by rw [hbad]; exact h.symm))
          filter_upwards [hev] with q hq
          rw [hf]; simp only; rw [hq]
  have hinv : ∀ a : ZMod P.n, g (g a) = a := by
    intro a
    by_cases hTF : tFwd a
    · have hbi : ¬ bad a := hTF.1
      have hbi1 : bad (a + 1) := hTF.2
      set F := fwd (a + 1) with hFdef
      have hga : g a = a + (F : ZMod P.n) := by rw [hg]; simp only [if_pos hTF, ← hFdef]
      have hF1 : 1 ≤ F := by
        rw [Nat.one_le_iff_ne_zero]; intro h
        have hs := hfwd_spec (a + 1); rw [← hFdef, h] at hs
        simp only [Nat.cast_zero, add_zero] at hs; exact hs hbi1
      have hlast_bad : bad (a + (F : ZMod P.n)) := by
        have hb := hfwd_min (a + 1) (F - 1) (by omega)
        have he : (a + 1) + (((F - 1 : ℕ)) : ZMod P.n) = a + (F : ZMod P.n) := by
          rw [Nat.cast_sub hF1]; push_cast; ring
        rwa [he] at hb
      have hnext_nbad : ¬ bad (a + (F : ZMod P.n) + 1) := by
        have hs := hfwd_spec (a + 1)
        have he : (a + 1) + ((F : ℕ) : ZMod P.n) = a + (F : ZMod P.n) + 1 := by ring
        rw [← hFdef, he] at hs; exact hs
      have hTFga : ¬ tFwd (a + (F : ZMod P.n)) := fun h => hnext_nbad h.2
      have hTBga : tBwd (a + (F : ZMod P.n)) := ⟨hlast_bad, hnext_nbad⟩
      have hbwdF : bwd (a + (F : ZMod P.n)) = F := by
        rw [hbwd, Nat.find_eq_iff]
        refine ⟨?_, ?_⟩
        · have he : a + (F : ZMod P.n) - (F : ZMod P.n) = a := by ring
          rw [he]; exact hbi
        · intro s hs hns
          have hb := hfwd_min (a + 1) (F - 1 - s) (by omega)
          have he : (a + 1) + ((F - 1 - s : ℕ) : ZMod P.n) = a + (F : ZMod P.n) - (s : ZMod P.n) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hF1]; push_cast; ring
          rw [he] at hb; exact hns hb
      rw [hga, hg]; simp only [if_neg hTFga, if_pos hTBga, hbwdF]; ring
    · by_cases hTB : tBwd a
      · have hbi : bad a := hTB.1
        have hbi1 : ¬ bad (a + 1) := hTB.2
        set B := bwd a with hBdef
        have hga : g a = a - (B : ZMod P.n) := by
          rw [hg]; simp only [if_neg hTF, if_pos hTB, ← hBdef]
        have hB1 : 1 ≤ B := by
          rw [Nat.one_le_iff_ne_zero]; intro h
          have hs := hbwd_spec a; rw [← hBdef, h] at hs
          simp only [Nat.cast_zero, sub_zero] at hs; exact hs hbi
        have hentry_nbad : ¬ bad (a - (B : ZMod P.n)) := hbwd_spec a
        have hentry_bad1 : bad (a - (B : ZMod P.n) + 1) := by
          have hb := hbwd_min a (B - 1) (by omega)
          have he : a - ((B - 1 : ℕ) : ZMod P.n) = a - (B : ZMod P.n) + 1 := by
            rw [Nat.cast_sub hB1]; push_cast; ring
          rwa [he] at hb
        have hTFga : tFwd (a - (B : ZMod P.n)) := ⟨hentry_nbad, hentry_bad1⟩
        have hfwdB : fwd (a - (B : ZMod P.n) + 1) = B := by
          rw [hfwd, Nat.find_eq_iff]
          refine ⟨?_, ?_⟩
          · have he : a - (B : ZMod P.n) + 1 + (B : ZMod P.n) = a + 1 := by ring
            rw [he]; exact hbi1
          · intro s hs hns
            have hb := hbwd_min a (B - 1 - s) (by omega)
            have he : a - ((B - 1 - s : ℕ) : ZMod P.n)
                = a - (B : ZMod P.n) + 1 + (s : ZMod P.n) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]; push_cast; ring
            rw [he] at hb; exact hns hb
        rw [hga, hg]; simp only [if_pos hTFga, hfwdB]; ring
      · rw [hg]; simp only [if_neg hTF, if_neg hTB]
  have hgne : ∀ i, i ≠ e → g i ≠ e := by
    intro i hie0
    by_cases hTF : tFwd i
    · have hbi1 : bad (i + 1) := hTF.2
      set F := fwd (i + 1) with hFg
      have hF1 : 1 ≤ F := by
        rw [Nat.one_le_iff_ne_zero]; intro h
        have hs := hfwd_spec (i + 1); rw [← hFg, h] at hs
        simp only [Nat.cast_zero, add_zero] at hs; exact hs hbi1
      have hlast_bad : bad (i + (F : ZMod P.n)) := by
        have hb := hfwd_min (i + 1) (F - 1) (by omega)
        have he : (i + 1) + (((F - 1 : ℕ)) : ZMod P.n) = i + (F : ZMod P.n) := by
          rw [Nat.cast_sub hF1]; push_cast; ring
        rwa [he] at hb
      have hgi : g i = i + (F : ZMod P.n) := by rw [hg]; simp only [if_pos hTF, ← hFg]
      rw [hgi]; intro h; exact hnbe (h ▸ hlast_bad)
    · by_cases hTB : tBwd i
      · have hbi : bad i := hTB.1
        set B := bwd i with hBg
        have hB1 : 1 ≤ B := by
          rw [Nat.one_le_iff_ne_zero]; intro h
          have hs := hbwd_spec i; rw [← hBg, h] at hs
          simp only [Nat.cast_zero, sub_zero] at hs; exact hs hbi
        have hentry_bad1 : bad (i - (B : ZMod P.n) + 1) := by
          have hb := hbwd_min i (B - 1) (by omega)
          have he : i - ((B - 1 : ℕ) : ZMod P.n) = i - (B : ZMod P.n) + 1 := by
            rw [Nat.cast_sub hB1]; push_cast; ring
          rwa [he] at hb
        have hgi : g i = i - (B : ZMod P.n) := by rw [hg]; simp only [if_neg hTF, if_pos hTB, ← hBg]
        rw [hgi]; intro h
        apply hnbe1; rw [← h]; exact hentry_bad1
      · rw [hg]; simp only [if_neg hTF, if_neg hTB]; exact hie0
  filter_upwards [hpair] with q hq
  have hsum : (∑ i ∈ Finset.univ.erase e, (f i q - f i q₀)) = 0 := by
    refine Finset.sum_involution (fun i _ => g i)
      (fun i hi => ?_) (fun i hi hne => ?_)
      (fun i hi => Finset.mem_erase.mpr ⟨hgne i (Finset.ne_of_mem_erase hi), Finset.mem_univ _⟩)
      (fun i _ => hinv i)
    · have := hq i hi; linarith [this]
    · intro hgi
      have := hq i hi
      rw [hgi] at this; apply hne; linarith [this]
  have hwd : (∑ i, (f i q - f i q₀))
      = (∑ i ∈ Finset.univ.erase e, (f i q - f i q₀)) + (f e q - f e q₀) :=
    (Finset.sum_erase_add Finset.univ (fun i => f i q - f i q₀) (Finset.mem_univ e)).symm
  have hwind : P.winding q - P.winding q₀ = ∑ i, (f i q - f i q₀) := by
    unfold winding; rw [← Finset.sum_sub_distrib]
  have hkey : P.winding q - P.winding q₀ = f e q - f e q₀ := by
    rw [hwind, hwd, hsum, zero_add]
  show P.winding q - f e q = P.winding q₀ - f e q₀
  linarith [hkey]

lemma winding_sub_edge_const_near (q₀ : ℝ × ℝ) (e : ZMod P.n)
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j)
    (h1e : (P.vert e).2 ≠ q₀.2)
    (h2e : (P.vert (e + 1)).2 ≠ q₀.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ Metric.ball q₀ ρ,
      P.winding q - edgeWind (P.vert e) (P.vert (e + 1)) q =
        P.winding q₀ -
          edgeWind (P.vert e) (P.vert (e + 1)) q₀ := by
  have hev :=
    winding_sub_edge_eventually_eq_full P q₀ e hoff h1e h2e
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ, hρ, hball⟩ := hev
  exact ⟨ρ, hρ, fun q hq => hball hq⟩

/-- Exact winding jump across one locally isolated nonhorizontal edge. The
positive-cross point has winding one larger than the negative-cross point. -/
lemma winding_jump_one_near_isolated (q₀ : ℝ × ℝ) (e : ZMod P.n)
    (hoff : ∀ j, j ≠ e → q₀ ∉ P.edgeSeg j)
    (h1e : (P.vert e).2 ≠ q₀.2)
    (h2e : (P.vert (e + 1)).2 ≠ q₀.2)
    (hne : (P.vert e).2 ≠ (P.vert (e + 1)).2) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ pL ∈ Metric.ball q₀ ρ, ∀ pR ∈ Metric.ball q₀ ρ,
        min (P.vert e).2 (P.vert (e + 1)).2 < pL.2 →
        pL.2 < max (P.vert e).2 (P.vert (e + 1)).2 →
        min (P.vert e).2 (P.vert (e + 1)).2 < pR.2 →
        pR.2 < max (P.vert e).2 (P.vert (e + 1)).2 →
        0 < cross (P.vert (e + 1) - P.vert e) (pL - P.vert e) →
        cross (P.vert (e + 1) - P.vert e) (pR - P.vert e) < 0 →
        P.winding pL - P.winding pR = 1 := by
  obtain ⟨ρ, hρ, hball⟩ :=
    winding_sub_edge_const_near P q₀ e hoff h1e h2e
  refine ⟨ρ, hρ, ?_⟩
  intro pL hpL pR hpR hLlo hLhi hRlo hRhi hLcross hRcross
  have hLc := hball pL hpL
  have hRc := hball pR hpR
  have hjump :=
    edgeWind_jump_one (P.vert e) (P.vert (e + 1)) pL pR hne
      hLlo hLhi hRlo hRhi hLcross hRcross
  linarith

end RealCycle

#print axioms RealCycle.winding_eq_zero_of_left
#print axioms RealCycle.windingSupport_bounded
#print axioms RealCycle.winding_integrable
#print axioms RealCycle.greens_theorem
#print axioms RealCycle.edgeWind_jump_one
#print axioms RealCycle.edgeWind_eventually_eq
#print axioms RealCycle.winding_eventually_eq_generic
#print axioms RealCycle.winding_eventually_eq_full
#print axioms RealCycle.winding_const_of_isPreconnected
#print axioms RealCycle.winding_jump_one_near_isolated

end MathLab.PolygonRearrangement.PolygonWindingOrientationScratch
