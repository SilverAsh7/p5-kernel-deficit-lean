/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonJordanBridgeScratch
import Mathlib

/-!
# Finite geometry for a strict polygon-ear selector

This off-aggregate module is the finite front half of the de Berg/Meisters
ear construction, stated directly for the redundant-vertex-tolerant
`Schoenflies.PrePolygon` representation already produced from MathLab
polygons.  From a strict convex corner it either obtains an empty ear
triangle or chooses, among the other vertices in that triangle, one of
maximal depth toward the apex.  No ear theorem, triangulation, area theorem,
or admitted project declaration is imported.
-/

open Set
open scoped BigOperators

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonEarSelectorGeometryScratch

/-- Closed counterclockwise triangle, expressed by its three oriented
half-plane inequalities. -/
def inTriangle (a b c x : E) : Prop :=
  0 ≤ PlanarArea.det2 (b - a) (x - a) ∧
  0 ≤ PlanarArea.det2 (c - b) (x - b) ∧
  0 ≤ PlanarArea.det2 (a - c) (x - c)

/-- Strict left-turn determinant at a cyclic polygon vertex. -/
def cornerDet {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) : ℝ :=
  PlanarArea.det2 (P.vertex i - P.vertex (i - 1))
    (P.vertex (i + 1) - P.vertex i)

/-- Depth below the base of the corner triangle, measured toward its apex. -/
def cornerDepth {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) (x : E) : ℝ :=
  PlanarArea.det2 (P.vertex (i - 1) - P.vertex (i + 1))
    (x - P.vertex (i + 1))

/-- A strict geometric ear: the corner is a strict left turn and no other
listed vertex belongs to its closed corner triangle. -/
def IsEarVertex {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) : Prop :=
  0 < cornerDet P i ∧
    ∀ j, j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
      ¬ inTriangle (P.vertex (i - 1)) (P.vertex i)
        (P.vertex (i + 1)) (P.vertex j)

/-- An internal diagonal candidate: nonadjacent endpoints and open chord
disjoint from every old boundary edge. -/
def IsDiagonal {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i j : ZMod (m + 3)) : Prop :=
  i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i ∧
    ∀ k : ZMod (m + 3),
      Disjoint (openSegment ℝ (P.vertex i) (P.vertex j)) (P.edge k)

/-- The determinant on the first corner leg is positive at the apex and
zero on its endpoints, in the forms used by the deep-chord argument. -/
theorem cornerDet_eq_baseDet {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) :
    cornerDet P i =
      PlanarArea.det2 (P.vertex i - P.vertex (i - 1))
        (P.vertex (i + 1) - P.vertex (i - 1)) := by
  simp only [cornerDet, PlanarArea.det2, PiLp.sub_apply]
  ring

/-- The base chord of a weakly counterclockwise triangle lies in all three
closed half-planes. -/
theorem inTriangle_of_mem_segment_fst_thd (a b c x : E)
    (hdet : 0 ≤ PlanarArea.det2 (b - a) (c - a))
    (hx : x ∈ segment ℝ a c) :
    inTriangle a b c x := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  simp only [inTriangle, PlanarArea.det2, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdet ⊢
  constructor
  · nlinarith [mul_nonneg ht0 hdet]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hdet]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hdet]

/-- If the strict corner triangle contains no other listed vertex, the
corner is already an ear by definition. -/
theorem isEarVertex_of_empty {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) (hconv : 0 < cornerDet P i)
    (hempty : ∀ j, j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
      ¬ inTriangle (P.vertex (i - 1)) (P.vertex i)
        (P.vertex (i + 1)) (P.vertex j)) :
    IsEarVertex P i :=
  ⟨hconv, hempty⟩

/-- A nonempty finite set of non-corner vertices contained in the corner
triangle has a member of maximal depth toward the apex. -/
theorem exists_deepest_contained {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3))
    (hne : ∃ j : ZMod (m + 3),
      j ≠ i - 1 ∧ j ≠ i ∧ j ≠ i + 1 ∧
        inTriangle (P.vertex (i - 1)) (P.vertex i)
          (P.vertex (i + 1)) (P.vertex j)) :
    ∃ w : ZMod (m + 3),
      (w ≠ i - 1 ∧ w ≠ i ∧ w ≠ i + 1 ∧
        inTriangle (P.vertex (i - 1)) (P.vertex i)
          (P.vertex (i + 1)) (P.vertex w)) ∧
      ∀ j : ZMod (m + 3),
        j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
        inTriangle (P.vertex (i - 1)) (P.vertex i)
          (P.vertex (i + 1)) (P.vertex j) →
        cornerDepth P i (P.vertex j) ≤
          cornerDepth P i (P.vertex w) := by
  classical
  let S : Finset (ZMod (m + 3)) :=
    Finset.univ.filter (fun j =>
      j ≠ i - 1 ∧ j ≠ i ∧ j ≠ i + 1 ∧
        inTriangle (P.vertex (i - 1)) (P.vertex i)
          (P.vertex (i + 1)) (P.vertex j))
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj⟩
  obtain ⟨w, hwS, hwmax⟩ :=
    Finset.exists_max_image S (fun j => cornerDepth P i (P.vertex j)) hSne
  have hw : w ≠ i - 1 ∧ w ≠ i ∧ w ≠ i + 1 ∧
      inTriangle (P.vertex (i - 1)) (P.vertex i)
        (P.vertex (i + 1)) (P.vertex w) := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hwS
  refine ⟨w, hw, ?_⟩
  intro j hj₁ hj₂ hj₃ hjT
  apply hwmax j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hj₁, hj₂, hj₃, hjT⟩

/-- At any supplied strict convex corner, either the corner itself is an ear
or the construction chooses a deepest contained vertex. -/
theorem ear_or_deepest_at {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) (hconv : 0 < cornerDet P i) :
    IsEarVertex P i ∨
      ∃ w : ZMod (m + 3),
        (w ≠ i - 1 ∧ w ≠ i ∧ w ≠ i + 1 ∧
          inTriangle (P.vertex (i - 1)) (P.vertex i)
            (P.vertex (i + 1)) (P.vertex w)) ∧
        ∀ j : ZMod (m + 3),
          j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
          inTriangle (P.vertex (i - 1)) (P.vertex i)
            (P.vertex (i + 1)) (P.vertex j) →
          cornerDepth P i (P.vertex j) ≤
            cornerDepth P i (P.vertex w) := by
  classical
  by_cases hne : ∃ j : ZMod (m + 3),
      j ≠ i - 1 ∧ j ≠ i ∧ j ≠ i + 1 ∧
        inTriangle (P.vertex (i - 1)) (P.vertex i)
          (P.vertex (i + 1)) (P.vertex j)
  · exact Or.inr (exists_deepest_contained P i hne)
  · left
    push Not at hne
    exact isEarVertex_of_empty P i hconv hne

/-! ## Affine triangle-boundary helpers for the deep chord -/

private theorem det2_affine_seg (u w e₀ e₁ : E) (s : ℝ) :
    PlanarArea.det2 u (((1 - s) • e₀ + s • e₁) - w) =
      (1 - s) * PlanarArea.det2 u (e₀ - w) +
        s * PlanarArea.det2 u (e₁ - w) := by
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem det2_bary_sum (a b c z : E) :
    PlanarArea.det2 (b - a) (z - a) +
        PlanarArea.det2 (c - b) (z - b) +
        PlanarArea.det2 (a - c) (z - c) =
      PlanarArea.det2 (b - a) (c - a) := by
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- A point in the closed triangle whose first half-plane functional
vanishes lies on the first triangle side. -/
theorem mem_segment_ab_of_inTriangle_fst_zero (a b c z : E)
    (hD : 0 < PlanarArea.det2 (b - a) (c - a))
    (hz : inTriangle a b c z)
    (hf₁ : PlanarArea.det2 (b - a) (z - a) = 0) :
    z ∈ segment ℝ a b := by
  obtain ⟨_, hf₂, hf₃⟩ := hz
  let D := PlanarArea.det2 (b - a) (c - a)
  let r := PlanarArea.det2 (a - c) (z - c) / D
  have hr₀ : 0 ≤ r := div_nonneg hf₃ hD.le
  have hsum := det2_bary_sum a b c z
  rw [hf₁] at hsum
  have hr₁ : r ≤ 1 := by
    dsimp [r, D]
    rw [div_le_one hD]
    linarith
  refine ⟨1 - r, r, by linarith, hr₀, by ring, ?_⟩
  have heq₀ : (z 0 - a 0) * D =
      PlanarArea.det2 (a - c) (z - c) * (b 0 - a 0) := by
    dsimp [D]
    simp only [PlanarArea.det2, PiLp.sub_apply] at hf₁ ⊢
    linear_combination (c 0 - a 0) * hf₁
  have heq₁ : (z 1 - a 1) * D =
      PlanarArea.det2 (a - c) (z - c) * (b 1 - a 1) := by
    dsimp [D]
    simp only [PlanarArea.det2, PiLp.sub_apply] at hf₁ ⊢
    linear_combination (c 1 - a 1) * hf₁
  have hDne : D ≠ 0 := ne_of_gt hD
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [r]
    field_simp
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [r]
    field_simp
    linarith

/-- A point in the closed triangle whose second half-plane functional
vanishes lies on the second triangle side. -/
theorem mem_segment_bc_of_inTriangle_snd_zero (a b c z : E)
    (hD : 0 < PlanarArea.det2 (b - a) (c - a))
    (hz : inTriangle a b c z)
    (hf₂ : PlanarArea.det2 (c - b) (z - b) = 0) :
    z ∈ segment ℝ b c := by
  obtain ⟨hf₁, _, hf₃⟩ := hz
  let D := PlanarArea.det2 (b - a) (c - a)
  let r := PlanarArea.det2 (b - a) (z - a) / D
  have hr₀ : 0 ≤ r := div_nonneg hf₁ hD.le
  have hsum := det2_bary_sum a b c z
  rw [hf₂] at hsum
  have hr₁ : r ≤ 1 := by
    dsimp [r, D]
    rw [div_le_one hD]
    linarith
  refine ⟨1 - r, r, by linarith, hr₀, by ring, ?_⟩
  have heq₀ : (z 0 - b 0) * D =
      PlanarArea.det2 (b - a) (z - a) * (c 0 - b 0) := by
    dsimp [D]
    simp only [PlanarArea.det2, PiLp.sub_apply] at hf₂ ⊢
    linear_combination (a 0 - b 0) * hf₂
  have heq₁ : (z 1 - b 1) * D =
      PlanarArea.det2 (b - a) (z - a) * (c 1 - b 1) := by
    dsimp [D]
    simp only [PlanarArea.det2, PiLp.sub_apply] at hf₂ ⊢
    linear_combination (a 1 - b 1) * hf₂
  have hDne : D ≠ 0 := ne_of_gt hD
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [r]
    field_simp
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [r]
    field_simp
    linarith

private theorem first_exit_two_affine (α₁ β₁ α₂ β₂ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : β₁ < 0 ∨ β₂ < 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      0 ≤ (1 - u) * α₁ + u * β₁ ∧
      0 ≤ (1 - u) * α₂ + u * β₂ ∧
      ((1 - u) * α₁ + u * β₁ = 0 ∨
        (1 - u) * α₂ + u * β₂ = 0) := by
  let u₁ : ℝ := if β₁ < 0 then α₁ / (α₁ - β₁) else 1
  let u₂ : ℝ := if β₂ < 0 then α₂ / (α₂ - β₂) else 1
  have hu₁pos : 0 < u₁ := by
    dsimp [u₁]
    split_ifs with h
    · exact div_pos hα₁ (by linarith)
    · norm_num
  have hu₂pos : 0 < u₂ := by
    dsimp [u₂]
    split_ifs with h
    · exact div_pos hα₂ (by linarith)
    · norm_num
  have hu₁le : u₁ ≤ 1 := by
    dsimp [u₁]
    split_ifs with h
    · rw [div_le_one (by linarith)]
      linarith
    · exact le_rfl
  have hu₂le : u₂ ≤ 1 := by
    dsimp [u₂]
    split_ifs with h
    · rw [div_le_one (by linarith)]
      linarith
    · exact le_rfl
  have hval₁ : ∀ u, 0 ≤ u → u ≤ u₁ →
      0 ≤ (1 - u) * α₁ + u * β₁ := by
    intro u hu₀ huu
    rcases le_or_gt (0 : ℝ) β₁ with hnonneg | hneg
    · nlinarith
    · dsimp [u₁] at huu
      rw [if_pos hneg, le_div_iff₀ (by linarith)] at huu
      nlinarith
  have hval₂ : ∀ u, 0 ≤ u → u ≤ u₂ →
      0 ≤ (1 - u) * α₂ + u * β₂ := by
    intro u hu₀ huu
    rcases le_or_gt (0 : ℝ) β₂ with hnonneg | hneg
    · nlinarith
    · dsimp [u₂] at huu
      rw [if_pos hneg, le_div_iff₀ (by linarith)] at huu
      nlinarith
  have hz₁ : β₁ < 0 → (1 - u₁) * α₁ + u₁ * β₁ = 0 := by
    intro hneg
    have hden : α₁ - β₁ ≠ 0 := ne_of_gt (by linarith)
    dsimp [u₁]
    rw [if_pos hneg]
    field_simp [hden]
    ring
  have hz₂ : β₂ < 0 → (1 - u₂) * α₂ + u₂ * β₂ = 0 := by
    intro hneg
    have hden : α₂ - β₂ ≠ 0 := ne_of_gt (by linarith)
    dsimp [u₂]
    rw [if_pos hneg]
    field_simp [hden]
    ring
  rcases le_total u₁ u₂ with hle | hle
  · rcases le_or_gt (0 : ℝ) β₁ with hnonneg | hneg
    · have h₂neg : β₂ < 0 := hβ.resolve_left (by simpa using hnonneg)
      have hu₁one : u₁ = 1 := by
        dsimp [u₁]
        rw [if_neg (by simpa using hnonneg)]
      have hu₂one : u₂ = 1 := le_antisymm hu₂le (hu₁one ▸ hle)
      refine ⟨u₂, hu₂pos, hu₂le, ?_, ?_, Or.inr (hz₂ h₂neg)⟩
      · exact hval₁ u₂ hu₂pos.le (by rw [hu₂one, hu₁one])
      · exact hval₂ u₂ hu₂pos.le le_rfl
    · exact ⟨u₁, hu₁pos, hu₁le,
        le_of_eq (hz₁ hneg).symm,
        hval₂ u₁ hu₁pos.le hle, Or.inl (hz₁ hneg)⟩
  · rcases le_or_gt (0 : ℝ) β₂ with hnonneg | hneg
    · have h₁neg : β₁ < 0 := hβ.resolve_right (by simpa using hnonneg)
      have hu₂one : u₂ = 1 := by
        dsimp [u₂]
        rw [if_neg (by simpa using hnonneg)]
      have hu₁one : u₁ = 1 := le_antisymm hu₁le (hu₂one ▸ hle)
      refine ⟨u₁, hu₁pos, hu₁le, ?_, ?_, Or.inl (hz₁ h₁neg)⟩
      · exact hval₁ u₁ hu₁pos.le le_rfl
      · exact hval₂ u₁ hu₁pos.le (by rw [hu₁one, hu₂one])
    · exact ⟨u₂, hu₂pos, hu₂le,
        hval₁ u₂ hu₂pos.le hle,
        le_of_eq (hz₂ hneg).symm, Or.inr (hz₂ hneg)⟩

/-- If an edge contains a point strictly inside the two leg half-planes and
strictly deeper than level `d`, then either the edge exits through a leg at
depth `> d`, or one of its endpoints is a deeper point of the closed
triangle. -/
theorem deep_segment_exit (a b c : E) (d : ℝ) (hd : 0 ≤ d)
    (hbase : 0 < PlanarArea.det2 (b - a) (c - a))
    (e₀ e₁ p : E)
    (hf₁p : 0 < PlanarArea.det2 (b - a) (p - a))
    (hf₂p : 0 < PlanarArea.det2 (c - b) (p - b))
    (hf₃p : d < PlanarArea.det2 (a - c) (p - c))
    (hpseg : p ∈ segment ℝ e₀ e₁) :
    (∃ q ∈ segment ℝ e₀ e₁,
      q ∈ segment ℝ a b ∧ d < PlanarArea.det2 (a - c) (q - c)) ∨
    (∃ q ∈ segment ℝ e₀ e₁,
      q ∈ segment ℝ b c ∧ d < PlanarArea.det2 (a - c) (q - c)) ∨
    (∃ e, (e = e₀ ∨ e = e₁) ∧ inTriangle a b c e ∧
      d < PlanarArea.det2 (a - c) (e - c)) := by
  let f₁ : E → ℝ := fun x => PlanarArea.det2 (b - a) (x - a)
  let f₂ : E → ℝ := fun x => PlanarArea.det2 (c - b) (x - b)
  let f₃ : E → ℝ := fun x => PlanarArea.det2 (a - c) (x - c)
  have hinTri : ∀ x, inTriangle a b c x ↔
      0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ 0 ≤ f₃ x := fun _ => Iff.rfl
  rw [segment_eq_image] at hpseg
  obtain ⟨s, ⟨hs₀, hs₁⟩, hps⟩ := hpseg
  have hps' : p = (1 - s) • e₀ + s • e₁ := by rw [← hps]
  have hf₃s : f₃ p = (1 - s) * f₃ e₀ + s * f₃ e₁ := by
    simpa only [f₃, hps'] using det2_affine_seg (a - c) c e₀ e₁ s
  have hdeep : d < f₃ e₀ ∨ d < f₃ e₁ := by
    by_contra hnot
    push Not at hnot
    have hle : f₃ p ≤ d := by
      rw [hf₃s]
      nlinarith [mul_le_mul_of_nonneg_left hnot.1 (by linarith : 0 ≤ 1 - s),
        mul_le_mul_of_nonneg_left hnot.2 hs₀]
    exact (not_lt_of_ge hle) hf₃p
  have he₀seg : e₀ ∈ segment ℝ e₀ e₁ := left_mem_segment ℝ e₀ e₁
  have he₁seg : e₁ ∈ segment ℝ e₀ e₁ := right_mem_segment ℝ e₀ e₁
  have key : ∀ e : E, (e = e₀ ∨ e = e₁) → e ∈ segment ℝ e₀ e₁ →
      d < f₃ e →
      (∃ q ∈ segment ℝ e₀ e₁,
        q ∈ segment ℝ a b ∧ d < PlanarArea.det2 (a - c) (q - c)) ∨
      (∃ q ∈ segment ℝ e₀ e₁,
        q ∈ segment ℝ b c ∧ d < PlanarArea.det2 (a - c) (q - c)) ∨
      (∃ e', (e' = e₀ ∨ e' = e₁) ∧ inTriangle a b c e' ∧
        d < PlanarArea.det2 (a - c) (e' - c)) := by
    intro e heEnds heseg hf₃e
    have hf₃nonneg : 0 ≤ f₃ e := le_trans hd hf₃e.le
    by_cases heTri : inTriangle a b c e
    · exact Or.inr (Or.inr ⟨e, heEnds, heTri, by simpa [f₃] using hf₃e⟩)
    · have hneg : f₁ e < 0 ∨ f₂ e < 0 := by
        by_contra hnot
        push Not at hnot
        exact heTri ((hinTri e).mpr ⟨hnot.1, hnot.2, hf₃nonneg⟩)
      obtain ⟨u, hu₀, hu₁, hv₁, hv₂, hzero⟩ :=
        first_exit_two_affine (f₁ p) (f₁ e) (f₂ p) (f₂ e)
          hf₁p hf₂p hneg
      let z := (1 - u) • p + u • e
      have hpseg' : p ∈ segment ℝ e₀ e₁ :=
        ⟨1 - s, s, by linarith, hs₀, by ring, by rw [← hps']⟩
      have hzseg : z ∈ segment ℝ e₀ e₁ :=
        convex_segment e₀ e₁ hpseg' heseg (by linarith) hu₀.le (by ring)
      have hf₁z : f₁ z = (1 - u) * f₁ p + u * f₁ e := by
        simpa only [f₁, z] using det2_affine_seg (b - a) a p e u
      have hf₂z : f₂ z = (1 - u) * f₂ p + u * f₂ e := by
        simpa only [f₂, z] using det2_affine_seg (c - b) b p e u
      have hf₃z : f₃ z = (1 - u) * f₃ p + u * f₃ e := by
        simpa only [f₃, z] using det2_affine_seg (a - c) c p e u
      have hf₃zd : d < f₃ z := by
        rw [hf₃z]
        nlinarith [mul_pos hu₀ (by linarith : 0 < f₃ e - d),
          mul_nonneg (by linarith : 0 ≤ 1 - u)
            (by linarith : 0 ≤ f₃ p - d)]
      have hzTri : inTriangle a b c z :=
        (hinTri z).mpr ⟨by simpa [hf₁z] using hv₁,
          by simpa [hf₂z] using hv₂, le_trans hd hf₃zd.le⟩
      rcases hzero with hzero | hzero
      · exact Or.inl ⟨z, hzseg,
          mem_segment_ab_of_inTriangle_fst_zero a b c z hbase hzTri
            (by rw [← hf₁z] at hzero; exact hzero),
          by simpa [f₃] using hf₃zd⟩
      · exact Or.inr (Or.inl ⟨z, hzseg,
          mem_segment_bc_of_inTriangle_snd_zero a b c z hbase hzTri
            (by rw [← hf₂z] at hzero; exact hzero),
          by simpa [f₃] using hf₃zd⟩)
  rcases hdeep with hdeep | hdeep
  · exact key e₀ (Or.inl rfl) he₀seg hdeep
  · exact key e₁ (Or.inr rfl) he₁seg hdeep

/-! ## Edge-incidence consequences of `PrePolygon.edges_meet` -/

private theorem vertex_not_mem_edge_of_ne {m : ℕ}
    (P : Schoenflies.PrePolygon m) {c i : ZMod (m + 3)}
    (hci : c ≠ i) (hci₁ : c ≠ i + 1) :
    P.vertex c ∉ P.edge i := by
  intro hc
  have h := P.edges_meet i c (Ne.symm hci)
    ⟨hc, left_mem_segment ℝ (P.vertex c) (P.vertex (c + 1))⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h
  · exact hci (P.vertex_inj h)
  · exact hci₁ (P.vertex_inj h)

/-- Edges whose two endpoint pairs are disjoint are disjoint as sets.  The
fourth endpoint inequality follows by cancelling the common successor. -/
private theorem edges_disjoint_of_indices {m : ℕ}
    (P : Schoenflies.PrePolygon m) {i j : ZMod (m + 3)}
    (hij : i ≠ j) (hi₁j : i + 1 ≠ j) (hij₁ : i ≠ j + 1) :
    Disjoint (P.edge i) (P.edge j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hA := P.edges_meet i j hij ⟨hzi, hzj⟩
  have hB := P.edges_meet j i (Ne.symm hij) ⟨hzj, hzi⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact hij (P.vertex_inj (hA.symm.trans hB))
  · exact hij₁ (P.vertex_inj (hA.symm.trans hB))
  · exact hi₁j (P.vertex_inj (hA.symm.trans hB))
  · exact hij (add_right_cancel (P.vertex_inj (hA.symm.trans hB)))

/-- Consecutive polygon edges meet only at their shared vertex. -/
private theorem edge_inter_succ_subset {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3)) :
    P.edge i ∩ P.edge (i + 1) ⊆ {P.vertex (i + 1)} := by
  intro z hz
  have hij : i ≠ i + 1 := Ne.symm (Schoenflies.ClosedPolygon.succ_ne_self i)
  have hA := P.edges_meet i (i + 1) hij hz
  have hB := P.edges_meet (i + 1) i (Ne.symm hij) ⟨hz.2, hz.1⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB ⊢
  rcases hA with hA | hA
  · rcases hB with hB | hB
    · exact absurd (P.vertex_inj (hA.symm.trans hB)) hij
    · exact absurd (P.vertex_inj (hA.symm.trans hB))
        (fun he => Schoenflies.PrePolygon.two_ne_zero' (m := m) (by linear_combination -he))
  · exact hA

/-- **The deepest-contained-vertex diagonal.**  At a strict convex corner,
join the apex to a vertex of maximal depth among the other vertices in the
closed corner triangle.  The open chord is nonadjacent and meets no polygon
edge.  This is the geometric core of the strict ear selector. -/
theorem deepest_contained_isDiagonal {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i w : ZMod (m + 3))
    (hconv : 0 < cornerDet P i)
    (hw₁ : w ≠ i - 1) (hw₂ : w ≠ i) (hw₃ : w ≠ i + 1)
    (hwT : inTriangle (P.vertex (i - 1)) (P.vertex i)
      (P.vertex (i + 1)) (P.vertex w))
    (hwmax : ∀ j : ZMod (m + 3),
      j ≠ i - 1 → j ≠ i → j ≠ i + 1 →
      inTriangle (P.vertex (i - 1)) (P.vertex i)
        (P.vertex (i + 1)) (P.vertex j) →
      cornerDepth P i (P.vertex j) ≤ cornerDepth P i (P.vertex w)) :
    IsDiagonal P i w := by
  classical
  set a := P.vertex (i - 1) with ha
  set b := P.vertex i with hb
  set c := P.vertex (i + 1) with hc
  set vw := P.vertex w with hvw
  set d := cornerDepth P i vw with hd_def
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    have h := hconv
    rw [cornerDet_eq_baseDet] at h
    rw [← ha, ← hb, ← hc] at h
    exact h
  have hd : d = PlanarArea.det2 (a - c) (vw - c) := by
    rw [hd_def]
    simp only [cornerDepth]
    rw [← ha, ← hc]
  obtain ⟨hw₁nn, hw₂nn, hw₃nn⟩ := hwT
  have hdnn : 0 ≤ d := by rw [hd]; exact hw₃nn
  have hf₁w : 0 < PlanarArea.det2 (b - a) (vw - a) := by
    rcases lt_or_eq_of_le hw₁nn with h | h
    · exact h
    · exfalso
      have hmem : vw ∈ segment ℝ a b :=
        mem_segment_ab_of_inTriangle_fst_zero a b c vw hbase
          ⟨hw₁nn, hw₂nn, hw₃nn⟩ h.symm
      have hmem' : P.vertex w ∈ P.edge (i - 1) := by
        rw [Schoenflies.PrePolygon.edge,
          show (i - 1 : ZMod (m + 3)) + 1 = i by ring,
          ← ha, ← hb, ← hvw]
        exact hmem
      exact (vertex_not_mem_edge_of_ne P hw₁
        (by rw [show (i - 1 : ZMod (m + 3)) + 1 = i by ring]; exact hw₂)) hmem'
  have hf₂w : 0 < PlanarArea.det2 (c - b) (vw - b) := by
    rcases lt_or_eq_of_le hw₂nn with h | h
    · exact h
    · exfalso
      have hmem : vw ∈ segment ℝ b c :=
        mem_segment_bc_of_inTriangle_snd_zero a b c vw hbase
          ⟨hw₁nn, hw₂nn, hw₃nn⟩ h.symm
      have hmem' : P.vertex w ∈ P.edge i := by
        rw [Schoenflies.PrePolygon.edge, ← hb, ← hc, ← hvw]
        exact hmem
      exact (vertex_not_mem_edge_of_ne P hw₂ hw₃) hmem'
  have hbary :
      PlanarArea.det2 (b - a) (vw - a) +
          PlanarArea.det2 (c - b) (vw - b) +
          PlanarArea.det2 (a - c) (vw - c) =
        PlanarArea.det2 (b - a) (c - a) :=
    det2_bary_sum a b c vw
  have hdBase : d < PlanarArea.det2 (b - a) (c - a) := by
    rw [hd]
    linarith
  have hmaxcone : ∀ j : ZMod (m + 3),
      inTriangle a b c (P.vertex j) →
      d < PlanarArea.det2 (a - c) (P.vertex j - c) →
      P.vertex j = b := by
    intro j hjT hjdeep
    by_cases hj₁ : j = i - 1
    · exfalso
      have hz : PlanarArea.det2 (a - c) (a - c) = 0 := by
        simp only [PlanarArea.det2, PiLp.sub_apply]
        ring
      rw [hj₁, ← ha, hz] at hjdeep
      linarith
    by_cases hj₂ : j = i
    · rw [hj₂, ← hb]
    by_cases hj₃ : j = i + 1
    · exfalso
      have hz : PlanarArea.det2 (a - c) (c - c) = 0 := by
        simp [PlanarArea.det2]
      rw [hj₃, ← hc, hz] at hjdeep
      linarith
    · exfalso
      have hmax := hwmax j hj₁ hj₂ hj₃ hjT
      have hcd : cornerDepth P i (P.vertex j) =
          PlanarArea.det2 (a - c) (P.vertex j - c) := by
        simp only [cornerDepth]
        rw [← ha, ← hc]
      rw [hcd] at hmax
      linarith
  refine ⟨Ne.symm hw₂, Ne.symm hw₃, ?_, ?_⟩
  · intro he
    exact hw₁ (by linear_combination he)
  intro k
  rw [Set.disjoint_left]
  intro p hpD hpk
  rw [openSegment_eq_image] at hpD
  obtain ⟨t, ⟨ht₀, ht₁⟩, hpt⟩ := hpD
  have hpb : p = (1 - t) • b + t • vw := by rw [← hpt]
  have hf₁pe : PlanarArea.det2 (b - a) (p - a) =
      t * PlanarArea.det2 (b - a) (vw - a) := by
    rw [hpb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₂pe : PlanarArea.det2 (c - b) (p - b) =
      t * PlanarArea.det2 (c - b) (vw - b) := by
    rw [hpb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₃pe : PlanarArea.det2 (a - c) (p - c) =
      (1 - t) * PlanarArea.det2 (a - c) (b - c) +
        t * PlanarArea.det2 (a - c) (vw - c) := by
    rw [hpb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₃b : PlanarArea.det2 (a - c) (b - c) =
      PlanarArea.det2 (b - a) (c - a) := by
    simp only [PlanarArea.det2, PiLp.sub_apply]
    ring
  have hf₁p : 0 < PlanarArea.det2 (b - a) (p - a) := by
    rw [hf₁pe]
    exact mul_pos ht₀ hf₁w
  have hf₂p : 0 < PlanarArea.det2 (c - b) (p - b) := by
    rw [hf₂pe]
    exact mul_pos ht₀ hf₂w
  have hf₃p : d < PlanarArea.det2 (a - c) (p - c) := by
    rw [hf₃pe, hf₃b, ← hd]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - t)
      (by linarith : (0 : ℝ) < PlanarArea.det2 (b - a) (c - a) - d)]
  by_cases hki₁ : k = i - 1
  · subst hki₁
    rw [Schoenflies.PrePolygon.edge,
      show (i - 1 : ZMod (m + 3)) + 1 = i by ring,
      ← ha, ← hb] at hpk
    obtain ⟨x, y, hx, hy, hxy, hp⟩ := hpk
    have hx₁ : x = 1 - y := by linarith
    have hzero : PlanarArea.det2 (b - a) (p - a) = 0 := by
      rw [← hp, hx₁]
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  by_cases hki : k = i
  · subst hki
    rw [Schoenflies.PrePolygon.edge, ← hb, ← hc] at hpk
    obtain ⟨x, y, hx, hy, hxy, hp⟩ := hpk
    have hx₁ : x = 1 - y := by linarith
    have hzero : PlanarArea.det2 (c - b) (p - b) = 0 := by
      rw [← hp, hx₁]
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  · have hpkseg : p ∈ segment ℝ (P.vertex k) (P.vertex (k + 1)) := by
      simpa only [Schoenflies.PrePolygon.edge] using hpk
    have hcross := deep_segment_exit a b c d hdnn hbase
      (P.vertex k) (P.vertex (k + 1)) p hf₁p hf₂p hf₃p hpkseg
    rcases hcross with ⟨q, hqseg, hqab, hqdeep⟩ |
        ⟨q, hqseg, hqbc, hqdeep⟩ | ⟨e, heEnds, heT, hedeep⟩
    · have hqk : q ∈ P.edge k := by
        simpa only [Schoenflies.PrePolygon.edge] using hqseg
      have hqleg : q ∈ P.edge (i - 1) := by
        rw [Schoenflies.PrePolygon.edge,
          show (i - 1 : ZMod (m + 3)) + 1 = i by ring,
          ← ha, ← hb]
        exact hqab
      by_cases hadj : k = i - 2
      · subst hadj
        have hqmem : q ∈ P.edge (i - 2) ∩ P.edge ((i - 2) + 1) := by
          refine ⟨hqk, ?_⟩
          simpa only [show (i - 2 : ZMod (m + 3)) + 1 = i - 1 by ring] using hqleg
        have hs := edge_inter_succ_subset P (i - 2) hqmem
        have hqa : q = a := by
          rw [Set.mem_singleton_iff,
            show (i - 2 : ZMod (m + 3)) + 1 = i - 1 by ring,
            ← ha] at hs
          exact hs
        have hz : PlanarArea.det2 (a - c) (a - c) = 0 := by
          simp only [PlanarArea.det2, PiLp.sub_apply]
          ring
        rw [hqa, hz] at hqdeep
        linarith
      · have hdisj : Disjoint (P.edge (i - 1)) (P.edge k) :=
          edges_disjoint_of_indices P
            (fun h => hki₁ h.symm)
            (by rw [show (i - 1 : ZMod (m + 3)) + 1 = i by ring]; exact Ne.symm hki)
            (fun he => hadj (by
              calc
                k = (k + 1) - 1 := by ring
                _ = (i - 1) - 1 := by rw [← he]
                _ = i - 2 := by ring))
        exact Set.disjoint_left.mp hdisj hqleg hqk
    · have hqk : q ∈ P.edge k := by
        simpa only [Schoenflies.PrePolygon.edge] using hqseg
      have hqleg : q ∈ P.edge i := by
        rw [Schoenflies.PrePolygon.edge, ← hb, ← hc]
        exact hqbc
      by_cases hadj : k = i + 1
      · subst hadj
        have hqmem : q ∈ P.edge i ∩ P.edge (i + 1) := ⟨hqleg, hqk⟩
        have hs := edge_inter_succ_subset P i hqmem
        have hqc : q = c := by
          rw [Set.mem_singleton_iff, ← hc] at hs
          exact hs
        have hz : PlanarArea.det2 (a - c) (c - c) = 0 := by
          simp [PlanarArea.det2]
        rw [hqc, hz] at hqdeep
        linarith
      · have hdisj : Disjoint (P.edge i) (P.edge k) :=
          edges_disjoint_of_indices P (Ne.symm hki)
            (fun h => hadj h.symm)
            (fun he => hki₁ (by
              calc
                k = (k + 1) - 1 := by ring
                _ = i - 1 := by rw [← he]))
        exact Set.disjoint_left.mp hdisj hqleg hqk
    · rcases heEnds with he | he
      · have hbe : P.vertex k = b :=
          hmaxcone k (by rw [← he]; exact heT) (by rw [← he]; exact hedeep)
        exact hki (P.vertex_inj (by rw [hbe, hb]))
      · have hbe : P.vertex (k + 1) = b :=
          hmaxcone (k + 1) (by rw [← he]; exact heT) (by rw [← he]; exact hedeep)
        have hk₁i : k + 1 = i := P.vertex_inj (by rw [hbe, hb])
        exact hki₁ (by linear_combination hk₁i)

/-- Front half of the ear theorem at a supplied strict convex corner: either
its corner triangle is already empty, or the deepest contained vertex gives
a genuine internal diagonal. -/
theorem ear_or_diagonal_at {m : ℕ} (P : Schoenflies.PrePolygon m)
    (i : ZMod (m + 3)) (hconv : 0 < cornerDet P i) :
    IsEarVertex P i ∨
      ∃ w : ZMod (m + 3), IsDiagonal P i w ∧ 0 < cornerDet P i := by
  rcases ear_or_deepest_at P i hconv with hear |
      ⟨w, ⟨hw₁, hw₂, hw₃, hwT⟩, hwmax⟩
  · exact Or.inl hear
  · exact Or.inr ⟨w,
      deepest_contained_isDiagonal P i w hconv hw₁ hw₂ hw₃ hwT hwmax,
      hconv⟩

#print axioms cornerDet_eq_baseDet
#print axioms inTriangle_of_mem_segment_fst_thd
#print axioms exists_deepest_contained
#print axioms ear_or_deepest_at
#print axioms mem_segment_ab_of_inTriangle_fst_zero
#print axioms mem_segment_bc_of_inTriangle_snd_zero
#print axioms deep_segment_exit
#print axioms deepest_contained_isDiagonal
#print axioms ear_or_diagonal_at

end MathLab.PolygonRearrangement.PolygonEarSelectorGeometryScratch
