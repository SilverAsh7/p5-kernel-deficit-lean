/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonSplitEarLiftScratch
import MathLab.Geometry.PolygonFinZModBridgeScratch
import MathLab.Geometry.B91Scratch

/-!
# The base of an empty polygon ear is a diagonal

For a simple polygon with at least four vertices, the chord joining the two
neighbours of a strict empty ear is nonadjacent and its open segment misses
every boundary edge.  The cardinality hypothesis is essential: for a
three-vertex polygon the same chord is the third boundary edge.
-/

open Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonEarBaseDiagonalScratch

open PolygonEarSelectorGeometryScratch
open PolygonSplitEarLiftScratch
open PolygonFinZModBridgeScratch
open B91Scratch

/-! ## Elementary segment and determinant helpers -/

/-- Two segments sharing an endpoint meet only there unless their other
endpoints point along the same ray. -/
private theorem segment_inter_eq_endpoint_of_not_sameRay {V : Type*}
    [AddCommGroup V] [Module ℝ V] (c x y : V)
    (h : ¬ SameRay ℝ (x - c) (y - c)) :
    segment ℝ c x ∩ segment ℝ c y = {c} := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzx, hzy⟩
    by_cases hzc : z = c
    · simp [hzc]
    · exfalso
      apply h
      have h₁ : SameRay ℝ (z - c) (x - z) := mem_segment_iff_sameRay.mp hzx
      have h₂ : SameRay ℝ (z - c) (y - z) := mem_segment_iff_sameRay.mp hzy
      have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hx : SameRay ℝ (z - c) (x - c) := by
        have hs := (SameRay.rfl : SameRay ℝ (z - c) (z - c)).add_right h₁
        rwa [show (z - c) + (x - z) = x - c by abel] at hs
      have hy : SameRay ℝ (z - c) (y - c) := by
        have hs := (SameRay.rfl : SameRay ℝ (z - c) (z - c)).add_right h₂
        rwa [show (z - c) + (y - z) = y - c by abel] at hs
      exact (hx.symm).trans hy (fun hz => absurd hz hzc')
  · simp [Set.singleton_subset_iff, left_mem_segment]

/-- Membership in a segment from an affine representation. -/
private theorem mem_segment_of_affine {x y z : E} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hy : y = (1 - t) • x + t • z) :
    y ∈ segment ℝ x z :=
  ⟨1 - t, t, by linarith, ht₀, by ring, by rw [hy]⟩

/-- A determinant functional is affine along a segment. -/
private theorem det2_affine_seg (u w e₀ e₁ : E) (s : ℝ) :
    PlanarArea.det2 u (((1 - s) • e₀ + s • e₁) - w) =
      (1 - s) * PlanarArea.det2 u (e₀ - w) +
        s * PlanarArea.det2 u (e₁ - w) := by
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The three oriented subtriangle determinants sum to the total one. -/
private theorem det2_bary_sum (a b c z : E) :
    PlanarArea.det2 (b - a) (z - a) +
        PlanarArea.det2 (c - b) (z - b) +
        PlanarArea.det2 (a - c) (z - c) =
      PlanarArea.det2 (b - a) (c - a) := by
  simp only [PlanarArea.det2, PiLp.sub_apply]
  ring

/-- The direction determinant vanishes on its own segment. -/
private theorem det2_segment_zero (a b x : E)
    (hx : x ∈ segment ℝ a b) :
    PlanarArea.det2 (b - a) (x - a) = 0 := by
  obtain ⟨u, v, hu, hv, huv, hxeq⟩ := hx
  rw [← hxeq]
  have hu' : u = 1 - v := by linarith
  rw [hu']
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- First exit from two positive affine inequalities. -/
private theorem first_exit_two_affine (α₁ β₁ α₂ β₂ : ℝ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ : β₁ < 0 ∨ β₂ < 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      0 ≤ (1 - u) * α₁ + u * β₁ ∧
      0 ≤ (1 - u) * α₂ + u * β₂ := by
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
  rcases le_total u₁ u₂ with hle | hle
  · rcases le_or_gt (0 : ℝ) β₁ with hnonneg | hneg
    · have h₂neg : β₂ < 0 := hβ.resolve_left (by simpa using hnonneg)
      have hu₁one : u₁ = 1 := by
        dsimp [u₁]
        rw [if_neg (by simpa using hnonneg)]
      have hu₂one : u₂ = 1 := le_antisymm hu₂le (hu₁one ▸ hle)
      exact ⟨u₂, hu₂pos, hu₂le,
        hval₁ u₂ hu₂pos.le (by rw [hu₂one, hu₁one]),
        hval₂ u₂ hu₂pos.le le_rfl⟩
    · exact ⟨u₁, hu₁pos, hu₁le,
        hval₁ u₁ hu₁pos.le le_rfl,
        hval₂ u₁ hu₁pos.le hle⟩
  · rcases le_or_gt (0 : ℝ) β₂ with hnonneg | hneg
    · have h₁neg : β₁ < 0 := hβ.resolve_right (by simpa using hnonneg)
      have hu₂one : u₂ = 1 := by
        dsimp [u₂]
        rw [if_neg (by simpa using hnonneg)]
      have hu₁one : u₁ = 1 := le_antisymm hu₁le (hu₂one ▸ hle)
      exact ⟨u₁, hu₁pos, hu₁le,
        hval₁ u₁ hu₁pos.le le_rfl,
        hval₂ u₁ hu₁pos.le (by rw [hu₁one, hu₂one])⟩
    · exact ⟨u₂, hu₂pos, hu₂le,
        hval₁ u₂ hu₂pos.le hle,
        hval₂ u₂ hu₂pos.le le_rfl⟩

/-- Two planar vectors parallel to the same nonzero vector are parallel. -/
private theorem det2_eq_zero_of_common_parallel (d u v : E)
    (hu : PlanarArea.det2 d u = 0)
    (hv : PlanarArea.det2 d v = 0) (hd : d ≠ 0) :
    PlanarArea.det2 u v = 0 := by
  have hcoord : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hcoord with hd₀ | hd₁
  · have hident :
        PlanarArea.det2 u v * d 0 =
          u 0 * PlanarArea.det2 d v - v 0 * PlanarArea.det2 d u := by
      simp only [PlanarArea.det2]
      ring
    rw [hu, hv] at hident
    exact (mul_eq_zero.mp (by simpa using hident)).resolve_right hd₀
  · have hident :
        PlanarArea.det2 u v * d 1 =
          u 1 * PlanarArea.det2 d v - v 1 * PlanarArea.det2 d u := by
      simp only [PlanarArea.det2]
      ring
    rw [hu, hv] at hident
    exact (mul_eq_zero.mp (by simpa using hident)).resolve_right hd₁

/-- Collinearity plus a strictly sign-changing determinant coordinate puts
the zero point between the two endpoints. -/
private theorem mem_segment_of_collinear_between (u e₀ e₁ w : E)
    (hcol : PlanarArea.det2 (e₁ - e₀) (w - e₀) = 0)
    (hg₀ : PlanarArea.det2 u (e₀ - w) < 0)
    (hg₁ : 0 < PlanarArea.det2 u (e₁ - w)) :
    w ∈ segment ℝ e₀ e₁ := by
  let g₀ := PlanarArea.det2 u (e₀ - w)
  let g₁ := PlanarArea.det2 u (e₁ - w)
  let den := g₁ - g₀
  have hden : 0 < den := by
    dsimp [den, g₀, g₁]
    linarith
  have hdeneq : PlanarArea.det2 u (e₁ - e₀) = den := by
    dsimp [den, g₀, g₁]
    simp only [PlanarArea.det2, PiLp.sub_apply]
    ring
  have hdne : den ≠ 0 := ne_of_gt hden
  refine ⟨g₁ / den, -g₀ / den, by positivity,
    by
      rw [div_nonneg_iff]
      exact Or.inl ⟨by dsimp [g₀]; linarith, hden.le⟩,
    ?_, ?_⟩
  · field_simp
    dsimp [den]
    ring
  · have hx :
        w 0 * PlanarArea.det2 u (e₁ - e₀) =
          PlanarArea.det2 u (e₁ - w) * e₀ 0 -
            PlanarArea.det2 u (e₀ - w) * e₁ 0 := by
      simp only [PlanarArea.det2, PiLp.sub_apply] at hcol ⊢
      linear_combination -(u 0) * hcol
    have hy :
        w 1 * PlanarArea.det2 u (e₁ - e₀) =
          PlanarArea.det2 u (e₁ - w) * e₀ 1 -
            PlanarArea.det2 u (e₀ - w) * e₁ 1 := by
      simp only [PlanarArea.det2, PiLp.sub_apply] at hcol ⊢
      linear_combination -(u 1) * hcol
    rw [hdeneq] at hx hy
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [g₀, g₁]
      field_simp
      linarith [hx]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [g₀, g₁]
      field_simp
      linarith [hy]

/-- In a cyclic type of size at least four, three is nonzero. -/
private theorem three_ne_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    (3 : ZMod (m + 3)) ≠ 0 := by
  intro h
  rw [show (3 : ZMod (m + 3)) = ((3 : ℕ) : ZMod (m + 3)) by norm_num,
    ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd (by omega : 0 < 3) h
  omega

/-- The base misses the edge immediately before its first endpoint. -/
private theorem openBase_disjoint_prevEdge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hm : 1 ≤ m) (hear : IsEarVertex P k) :
    Disjoint
      (openSegment ℝ (P.vertex (k - 1)) (P.vertex (k + 1)))
      (P.edge (k - 2)) := by
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  let d := P.vertex (k - 2)
  have hthree : (3 : ZMod (m + 3)) ≠ 0 :=
    three_ne_zero_of_one_le hm
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    have h := hear.1
    rw [cornerDet_eq_baseDet] at h
    simpa only [a, b, c] using h
  have hac : a ≠ c := by
    exact fun h => Schoenflies.PrePolygon.pred_ne_succ k (P.vertex_inj h)
  have had : a ≠ d := by
    intro h
    exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
      have hi : k - 1 = k - 2 := P.vertex_inj h
      linear_combination hi)
  have hinter : segment ℝ a c ∩ P.edge (k - 2) = {a} := by
    rw [Schoenflies.PrePolygon.edge,
      show (k - 2 : ZMod (m + 3)) + 1 = k - 1 by ring,
      show P.vertex (k - 2) = d by rfl,
      show P.vertex (k - 1) = a by rfl,
      segment_symm ℝ d a]
    apply segment_inter_eq_endpoint_of_not_sameRay
    intro hsr
    have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
    have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
    obtain ⟨r, hr₀, hreq⟩ := hsr.exists_pos_left hca hda
    rcases le_total r 1 with hr₁ | hr₁
    · have hdseg : d ∈ segment ℝ a c := by
        apply mem_segment_of_affine hr₀.le hr₁
        have hh : d - a = r • (c - a) := hreq.symm
        rw [smul_sub] at hh
        have hd' : d = a + (r • c - r • a) := by
          rw [← hh]
          abel
        rw [hd', sub_smul, one_smul]
        abel
      have hdtri : inTriangle a b c d :=
        inTriangle_of_mem_segment_fst_thd a b c d hbase.le hdseg
      have hdprev : (k - 2 : ZMod (m + 3)) ≠ k - 1 := by
        intro h
        exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
          linear_combination -h)
      have hdcur : (k - 2 : ZMod (m + 3)) ≠ k := by
        intro h
        exact Schoenflies.PrePolygon.two_ne_zero' (m := m) (by
          linear_combination -h)
      have hdnext : (k - 2 : ZMod (m + 3)) ≠ k + 1 := by
        intro h
        exact hthree (by linear_combination -h)
      exact hear.2 (k - 2) hdprev hdcur hdnext (by
        simpa only [a, b, c, d] using hdtri)
    · have hrpos : (0 : ℝ) < r := hr₀
      have hinv₀ : (0 : ℝ) ≤ 1 / r := by positivity
      have hinv₁ : 1 / r ≤ 1 := by
        rw [div_le_one hrpos]
        exact hr₁
      have hcseg : c ∈ segment ℝ a d := by
        apply mem_segment_of_affine hinv₀ hinv₁
        have hca' : c - a = (1 / r) • (d - a) := by
          have hh : r • (c - a) = d - a := hreq
          rw [← hh, smul_smul, one_div, inv_mul_cancel₀ hr₀.ne', one_smul]
        rw [smul_sub] at hca'
        have hc' : c = a + ((1 / r) • d - (1 / r) • a) := by
          rw [← hca']
          abel
        rw [hc', sub_smul, one_smul]
        abel
      have hcEdge : c ∈ P.edge (k - 2) := by
        rw [Schoenflies.PrePolygon.edge,
          show (k - 2 : ZMod (m + 3)) + 1 = k - 1 by ring,
          show P.vertex (k - 2) = d by rfl,
          show P.vertex (k - 1) = a by rfl, segment_symm]
        exact hcseg
      apply (PolygonDiagonalSplitScratch.vertex_not_mem_edge_of_nonincident P
        (i := k + 1) (k := k - 2))
      · intro h
        exact hthree (by linear_combination -h)
      · intro h
        exact Schoenflies.PrePolygon.two_ne_zero' (m := m) (by
          linear_combination -h)
      · simpa only [c] using hcEdge
  rw [Set.disjoint_left]
  intro x hxbase hxedge
  have hxclosed : x ∈ segment ℝ a c := by
    exact openSegment_subset_segment ℝ a c (by simpa only [a, c] using hxbase)
  have hxa : x = a := by
    have hx : x ∈ segment ℝ a c ∩ P.edge (k - 2) := ⟨hxclosed, hxedge⟩
    rw [hinter, Set.mem_singleton_iff] at hx
    exact hx
  subst x
  rw [show P.vertex (k - 1) = a by rfl] at hxbase
  exact hac ((left_mem_openSegment_iff (𝕜 := ℝ)).mp hxbase)

/-- The base misses the edge immediately after its second endpoint. -/
private theorem openBase_disjoint_nextEdge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hm : 1 ≤ m) (hear : IsEarVertex P k) :
    Disjoint
      (openSegment ℝ (P.vertex (k - 1)) (P.vertex (k + 1)))
      (P.edge (k + 1)) := by
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  let d := P.vertex (k + 2)
  have hthree : (3 : ZMod (m + 3)) ≠ 0 :=
    three_ne_zero_of_one_le hm
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    have h := hear.1
    rw [cornerDet_eq_baseDet] at h
    simpa only [a, b, c] using h
  have hca : c ≠ a := by
    exact fun h => Schoenflies.PrePolygon.pred_ne_succ k (P.vertex_inj h.symm)
  have hcd : c ≠ d := by
    intro h
    exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
      have hi : k + 1 = k + 2 := P.vertex_inj h
      linear_combination -hi)
  have hinter : segment ℝ a c ∩ P.edge (k + 1) = {c} := by
    rw [segment_symm ℝ a c, Schoenflies.PrePolygon.edge,
      show (k + 1 : ZMod (m + 3)) + 1 = k + 2 by ring,
      show P.vertex (k + 1) = c by rfl,
      show P.vertex (k + 2) = d by rfl]
    apply segment_inter_eq_endpoint_of_not_sameRay
    intro hsr
    have hac : a - c ≠ 0 := sub_ne_zero.mpr hca.symm
    have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
    obtain ⟨r, hr₀, hreq⟩ := hsr.exists_pos_left hac hdc
    rcases le_total r 1 with hr₁ | hr₁
    · have hdseg : d ∈ segment ℝ c a := by
        apply mem_segment_of_affine hr₀.le hr₁
        have hh : d - c = r • (a - c) := hreq.symm
        rw [smul_sub] at hh
        have hd' : d = c + (r • a - r • c) := by
          rw [← hh]
          abel
        rw [hd', sub_smul, one_smul]
        abel
      have hdtri : inTriangle a b c d :=
        inTriangle_of_mem_segment_fst_thd a b c d hbase.le (by
          rwa [segment_symm] at hdseg)
      have hdprev : (k + 2 : ZMod (m + 3)) ≠ k - 1 := by
        intro h
        exact hthree (by linear_combination h)
      have hdcur : (k + 2 : ZMod (m + 3)) ≠ k := by
        intro h
        exact Schoenflies.PrePolygon.two_ne_zero' (m := m) (by
          linear_combination h)
      have hdnext : (k + 2 : ZMod (m + 3)) ≠ k + 1 := by
        intro h
        exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
          linear_combination h)
      exact hear.2 (k + 2) hdprev hdcur hdnext (by
        simpa only [a, b, c, d] using hdtri)
    · have hrpos : (0 : ℝ) < r := hr₀
      have hinv₀ : (0 : ℝ) ≤ 1 / r := by positivity
      have hinv₁ : 1 / r ≤ 1 := by
        rw [div_le_one hrpos]
        exact hr₁
      have haseg : a ∈ segment ℝ c d := by
        apply mem_segment_of_affine hinv₀ hinv₁
        have hac' : a - c = (1 / r) • (d - c) := by
          have hh : r • (a - c) = d - c := hreq
          rw [← hh, smul_smul, one_div, inv_mul_cancel₀ hr₀.ne', one_smul]
        rw [smul_sub] at hac'
        have ha' : a = c + ((1 / r) • d - (1 / r) • c) := by
          rw [← hac']
          abel
        rw [ha', sub_smul, one_smul]
        abel
      have haEdge : a ∈ P.edge (k + 1) := by
        rw [Schoenflies.PrePolygon.edge,
          show (k + 1 : ZMod (m + 3)) + 1 = k + 2 by ring,
          show P.vertex (k + 1) = c by rfl,
          show P.vertex (k + 2) = d by rfl]
        exact haseg
      apply (PolygonDiagonalSplitScratch.vertex_not_mem_edge_of_nonincident P
        (i := k - 1) (k := k + 1))
      · intro h
        exact Schoenflies.PrePolygon.two_ne_zero' (m := m) (by
          linear_combination h)
      · intro h
        exact hthree (by linear_combination h)
      · simpa only [a] using haEdge
  rw [Set.disjoint_left]
  intro x hxbase hxedge
  have hxclosed : x ∈ segment ℝ a c := by
    exact openSegment_subset_segment ℝ a c (by simpa only [a, c] using hxbase)
  have hxc : x = c := by
    have hx : x ∈ segment ℝ a c ∩ P.edge (k + 1) := ⟨hxclosed, hxedge⟩
    rw [hinter, Set.mem_singleton_iff] at hx
    exact hx
  subst x
  rw [show P.vertex (k + 1) = c by rfl] at hxbase
  have hac : a = c := by
    apply (right_mem_openSegment_iff (𝕜 := ℝ) (x := a) (y := c)).mp
    simpa only [a, c] using hxbase
  exact hca hac.symm

/-- The open ear base misses an edge having neither an ear vertex nor a base
endpoint as an endpoint.  The proof is a first-exit argument.  A transverse
crossing would put a point of that polygon edge in the strict ear triangle;
in the collinear case the edge would contain a base endpoint. -/
private theorem openBase_disjoint_foreignEdge {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k e : ZMod (m + 3))
    (hear : IsEarVertex P k)
    (heprev : e ≠ k - 2) (heleg₁ : e ≠ k - 1)
    (heleg₂ : e ≠ k) (henext : e ≠ k + 1) :
    Disjoint
      (openSegment ℝ (P.vertex (k - 1)) (P.vertex (k + 1)))
      (P.edge e) := by
  let a := P.vertex (k - 1)
  let b := P.vertex k
  let c := P.vertex (k + 1)
  let e₀ := P.vertex e
  let e₁ := P.vertex (e + 1)
  have hbase : 0 < PlanarArea.det2 (b - a) (c - a) := by
    have h := hear.1
    rw [cornerDet_eq_baseDet] at h
    simpa only [a, b, c] using h
  have he₀not : ¬ inTriangle a b c e₀ := by
    apply hear.2 e heleg₁ heleg₂ henext
  have he₁prev : e + 1 ≠ k - 1 := by
    intro h
    apply heprev
    linear_combination h
  have he₁cur : e + 1 ≠ k := by
    intro h
    apply heleg₁
    linear_combination h
  have he₁next : e + 1 ≠ k + 1 := by
    intro h
    apply heleg₂
    linear_combination h
  have he₁not : ¬ inTriangle a b c e₁ := by
    apply hear.2 (e + 1) he₁prev he₁cur he₁next
  rw [Set.disjoint_left]
  intro p hpbase hpedge
  have hpTri : inTriangle a b c p :=
    inTriangle_of_mem_segment_fst_thd a b c p hbase.le
      (openSegment_subset_segment ℝ a c (by simpa only [a, c] using hpbase))
  rw [openSegment_eq_image] at hpbase
  obtain ⟨t, ⟨ht₀, ht₁⟩, hpt⟩ := hpbase
  have hpaff : p = (1 - t) • a + t • c := by rw [← hpt]
  have hf₁p :
      PlanarArea.det2 (b - a) (p - a) =
        t * PlanarArea.det2 (b - a) (c - a) := by
    rw [hpaff]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₂p :
      PlanarArea.det2 (c - b) (p - b) =
        (1 - t) * PlanarArea.det2 (b - a) (c - a) := by
    rw [hpaff]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₃p : PlanarArea.det2 (a - c) (p - c) = 0 := by
    rw [hpaff]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf₁p_pos : 0 < PlanarArea.det2 (b - a) (p - a) := by
    rw [hf₁p]
    exact mul_pos ht₀ hbase
  have hf₂p_pos : 0 < PlanarArea.det2 (c - b) (p - b) := by
    rw [hf₂p]
    exact mul_pos (by linarith) hbase
  have hpedge' : p ∈ segment ℝ e₀ e₁ := by
    simpa only [e₀, e₁, Schoenflies.PrePolygon.edge] using hpedge
  rw [segment_eq_image] at hpedge'
  obtain ⟨s, ⟨hs₀, hs₁⟩, hps⟩ := hpedge'
  have hps' : p = (1 - s) • e₀ + s • e₁ := by rw [← hps]
  have hsne₀ : s ≠ 0 := by
    rintro rfl
    apply he₀not
    simpa [hps'] using hpTri
  have hsne₁ : s ≠ 1 := by
    rintro rfl
    apply he₁not
    simpa [hps'] using hpTri
  have hs₀' : 0 < s := lt_of_le_of_ne hs₀ (Ne.symm hsne₀)
  have hs₁' : s < 1 := lt_of_le_of_ne hs₁ hsne₁
  have hpseg : p ∈ segment ℝ e₀ e₁ :=
    ⟨1 - s, s, by linarith, hs₀, by ring, by rw [← hps']⟩
  have hf₁s :
      PlanarArea.det2 (b - a) (p - a) =
        (1 - s) * PlanarArea.det2 (b - a) (e₀ - a) +
          s * PlanarArea.det2 (b - a) (e₁ - a) := by
    rw [hps']
    exact det2_affine_seg (b - a) a e₀ e₁ s
  have hf₃s :
      PlanarArea.det2 (a - c) (p - c) =
        (1 - s) * PlanarArea.det2 (a - c) (e₀ - c) +
          s * PlanarArea.det2 (a - c) (e₁ - c) := by
    rw [hps']
    exact det2_affine_seg (a - c) c e₀ e₁ s
  have hf₃sum :
      (1 - s) * PlanarArea.det2 (a - c) (e₀ - c) +
          s * PlanarArea.det2 (a - c) (e₁ - c) = 0 := by
    rw [← hf₃s, hf₃p]
  have apexContra : ∀ z : E,
      z ∈ segment ℝ e₀ e₁ →
      0 < PlanarArea.det2 (a - c) (z - c) →
      ¬ inTriangle a b c z → False := by
    intro z hzseg hf₃z hznot
    have hneg :
        PlanarArea.det2 (b - a) (z - a) < 0 ∨
          PlanarArea.det2 (c - b) (z - b) < 0 := by
      by_contra h
      push Not at h
      exact hznot ⟨h.1, h.2, hf₃z.le⟩
    obtain ⟨u, hu₀, hu₁, hval₁, hval₂⟩ :=
      first_exit_two_affine
        (PlanarArea.det2 (b - a) (p - a))
        (PlanarArea.det2 (b - a) (z - a))
        (PlanarArea.det2 (c - b) (p - b))
        (PlanarArea.det2 (c - b) (z - b))
        hf₁p_pos hf₂p_pos hneg
    let v : ℝ := u / 2
    let q : E := (1 - v) • p + v • z
    have hv₀ : 0 < v := by dsimp [v]; linarith
    have hv₁ : v < 1 := by dsimp [v]; linarith
    have hqseg : q ∈ segment ℝ e₀ e₁ := by
      exact convex_segment e₀ e₁ hpseg hzseg
        (by linarith) hv₀.le (by ring)
    have hq₁ : 0 < PlanarArea.det2 (b - a) (q - a) := by
      have heq := det2_affine_seg (b - a) a p z v
      rw [show (1 - v) • p + v • z = q by rfl] at heq
      rw [heq]
      dsimp [v] at ⊢
      nlinarith
    have hq₂ : 0 < PlanarArea.det2 (c - b) (q - b) := by
      have heq := det2_affine_seg (c - b) b p z v
      rw [show (1 - v) • p + v • z = q by rfl] at heq
      rw [heq]
      dsimp [v] at ⊢
      nlinarith
    have hq₃ : 0 < PlanarArea.det2 (a - c) (q - c) := by
      have heq := det2_affine_seg (a - c) c p z v
      rw [show (1 - v) • p + v • z = q by rfl] at heq
      rw [heq, hf₃p]
      simpa only [mul_zero, zero_add] using mul_pos hv₀ hf₃z
    have hqOpen : q ∈ openCornerTriangle P k := by
      simpa only [openCornerTriangle, a, b, c] using ⟨hq₁, hq₂, hq₃⟩
    have hqCarrier : q ∈ P.carrier :=
      Schoenflies.PrePolygon.edge_subset_carrier e (by
        simpa only [Schoenflies.PrePolygon.edge, e₀, e₁] using hqseg)
    exact (openCornerTriangle_subset_compl_of_isEarVertex P k hear hqOpen) hqCarrier
  rcases lt_trichotomy (PlanarArea.det2 (a - c) (e₀ - c)) 0 with
      he₀neg | he₀zero | he₀pos
  · have he₁pos : 0 < PlanarArea.det2 (a - c) (e₁ - c) := by
      nlinarith
    exact apexContra e₁ (right_mem_segment ℝ e₀ e₁) he₁pos he₁not
  · have he₁zero : PlanarArea.det2 (a - c) (e₁ - c) = 0 := by
      nlinarith
    have hbary₀ := det2_bary_sum a b c e₀
    have hbary₁ := det2_bary_sum a b c e₁
    have hf₂e₀ :
        PlanarArea.det2 (c - b) (e₀ - b) =
          PlanarArea.det2 (b - a) (c - a) -
            PlanarArea.det2 (b - a) (e₀ - a) := by
      linarith
    have hf₂e₁ :
        PlanarArea.det2 (c - b) (e₁ - b) =
          PlanarArea.det2 (b - a) (c - a) -
            PlanarArea.det2 (b - a) (e₁ - a) := by
      linarith
    have hout₀ :
        PlanarArea.det2 (b - a) (e₀ - a) < 0 ∨
          PlanarArea.det2 (b - a) (c - a) <
            PlanarArea.det2 (b - a) (e₀ - a) := by
      rcases lt_or_ge (PlanarArea.det2 (b - a) (e₀ - a)) 0 with h | h
      · exact Or.inl h
      · right
        by_contra hle
        push Not at hle
        exact he₀not ⟨h, by rw [hf₂e₀]; linarith, le_of_eq he₀zero.symm⟩
    have hout₁ :
        PlanarArea.det2 (b - a) (e₁ - a) < 0 ∨
          PlanarArea.det2 (b - a) (c - a) <
            PlanarArea.det2 (b - a) (e₁ - a) := by
      rcases lt_or_ge (PlanarArea.det2 (b - a) (e₁ - a)) 0 with h | h
      · exact Or.inl h
      · right
        by_contra hle
        push Not at hle
        exact he₁not ⟨h, by rw [hf₂e₁]; linarith, le_of_eq he₁zero.symm⟩
    have hf₁plt :
        PlanarArea.det2 (b - a) (p - a) <
          PlanarArea.det2 (b - a) (c - a) := by
      rw [hf₁p]
      nlinarith
    have hac : a - c ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hbase
      simp [PlanarArea.det2] at hbase
    have hpar₁ : PlanarArea.det2 (a - c) (e₁ - e₀) = 0 := by
      simp only [PlanarArea.det2, PiLp.sub_apply] at he₀zero he₁zero ⊢
      linear_combination he₁zero - he₀zero
    have hpar₂ : PlanarArea.det2 (a - c) (a - e₀) = 0 := by
      simp only [PlanarArea.det2, PiLp.sub_apply] at he₀zero ⊢
      linear_combination -he₀zero
    have hcolA : PlanarArea.det2 (e₁ - e₀) (a - e₀) = 0 :=
      det2_eq_zero_of_common_parallel (a - c) (e₁ - e₀) (a - e₀)
        hpar₁ hpar₂ hac
    have haEdge : a ∈ segment ℝ e₀ e₁ := by
      rcases hout₀ with hlt₀ | hgt₀
      · have hgt₁ :
            PlanarArea.det2 (b - a) (c - a) <
              PlanarArea.det2 (b - a) (e₁ - a) := by
          rcases hout₁ with hlt₁ | hgt₁
          · exfalso
            nlinarith only [hf₁s, hf₁p_pos, hlt₀, hlt₁,
              hs₀, hs₁]
          · exact hgt₁
        exact mem_segment_of_collinear_between (b - a) e₀ e₁ a hcolA hlt₀
          (by linarith only [hbase, hgt₁])
      · have hlt₁ : PlanarArea.det2 (b - a) (e₁ - a) < 0 := by
          rcases hout₁ with hlt₁ | hgt₁
          · exact hlt₁
          · exfalso
            nlinarith only [hf₁s, hf₁plt, hgt₀, hgt₁,
              hs₀, hs₁]
        rw [segment_symm]
        apply mem_segment_of_collinear_between (b - a) e₁ e₀ a
        · simp only [PlanarArea.det2, PiLp.sub_apply] at hcolA ⊢
          linear_combination -hcolA
        · exact hlt₁
        · linarith only [hbase, hgt₀]
    have haOldEdge : a ∈ P.edge e := by
      simpa only [Schoenflies.PrePolygon.edge, e₀, e₁] using haEdge
    exact (PolygonDiagonalSplitScratch.vertex_not_mem_edge_of_nonincident P
      (i := k - 1) (k := e) heleg₁ (by
        simpa only [show (k - 1 : ZMod (m + 3)) - 1 = k - 2 by ring] using heprev))
      (by simpa only [a] using haOldEdge)
  · exact apexContra e₀ (left_mem_segment ℝ e₀ e₁) he₀pos he₀not

/-- The base chord of a strict empty ear is a genuine polygon diagonal.
The hypothesis `1 ≤ m` says that the `PrePolygon m` has at least four
vertices; it cannot be removed, since at `m = 0` the base is an old edge. -/
theorem isDiagonal_pred_succ_of_isEarVertex {m : ℕ}
    (P : Schoenflies.PrePolygon m) (k : ZMod (m + 3))
    (hm : 1 ≤ m) (hear : IsEarVertex P k) :
    IsDiagonal P (k - 1) (k + 1) := by
  have hthree : (3 : ZMod (m + 3)) ≠ 0 :=
    three_ne_zero_of_one_le hm
  refine ⟨Schoenflies.PrePolygon.pred_ne_succ k, ?_, ?_, ?_⟩
  · intro h
    exact Schoenflies.ClosedPolygon.succ_ne_self k (by
      linear_combination -h)
  · intro h
    exact hthree (by linear_combination h)
  · intro e
    by_cases heleg₁ : e = k - 1
    · subst e
      rw [Set.disjoint_left]
      intro x hxbase hxedge
      rw [openSegment_eq_image] at hxbase
      obtain ⟨t, ⟨ht₀, ht₁⟩, hxt⟩ := hxbase
      have hbase :
          0 < PlanarArea.det2
            (P.vertex k - P.vertex (k - 1))
            (P.vertex (k + 1) - P.vertex (k - 1)) := by
        simpa only [cornerDet_eq_baseDet] using hear.1
      have hpos :
          0 < PlanarArea.det2
            (P.vertex k - P.vertex (k - 1))
            (x - P.vertex (k - 1)) := by
        have heq :
            PlanarArea.det2
                (P.vertex k - P.vertex (k - 1))
                (x - P.vertex (k - 1)) =
              t * PlanarArea.det2
                (P.vertex k - P.vertex (k - 1))
                (P.vertex (k + 1) - P.vertex (k - 1)) := by
          rw [← hxt]
          simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact mul_pos ht₀ hbase
      have hzero := det2_segment_zero
        (P.vertex (k - 1)) (P.vertex k) x (by
          simpa only [Schoenflies.PrePolygon.edge,
            show (k - 1 : ZMod (m + 3)) + 1 = k by ring] using hxedge)
      exact (ne_of_gt hpos) hzero
    by_cases heleg₂ : e = k
    · subst e
      rw [Set.disjoint_left]
      intro x hxbase hxedge
      rw [openSegment_eq_image] at hxbase
      obtain ⟨t, ⟨ht₀, ht₁⟩, hxt⟩ := hxbase
      have hbase :
          0 < PlanarArea.det2
            (P.vertex k - P.vertex (k - 1))
            (P.vertex (k + 1) - P.vertex (k - 1)) := by
        simpa only [cornerDet_eq_baseDet] using hear.1
      have hpos :
          0 < PlanarArea.det2
            (P.vertex (k + 1) - P.vertex k)
            (x - P.vertex k) := by
        have heq :
            PlanarArea.det2
                (P.vertex (k + 1) - P.vertex k)
                (x - P.vertex k) =
              (1 - t) * PlanarArea.det2
                (P.vertex k - P.vertex (k - 1))
                (P.vertex (k + 1) - P.vertex (k - 1)) := by
          rw [← hxt]
          simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact mul_pos (by linarith) hbase
      have hzero := det2_segment_zero
        (P.vertex k) (P.vertex (k + 1)) x (by
          simpa only [Schoenflies.PrePolygon.edge] using hxedge)
      exact (ne_of_gt hpos) hzero
    by_cases heprev : e = k - 2
    · subst e
      exact openBase_disjoint_prevEdge P k hm hear
    by_cases henext : e = k + 1
    · subst e
      exact openBase_disjoint_nextEdge P k hm hear
    exact openBase_disjoint_foreignEdge P k e hear
      heprev heleg₁ heleg₂ henext

/-! ## Nontriviality witness and axiom report -/

/-- Trap-2 witness: a corner of the standard nondegenerate square satisfies
the theorem's hypotheses. -/
example :
    ∃ (P : Schoenflies.PrePolygon 1) (k : ZMod 4), IsEarVertex P k := by
  let hInjective : Function.Injective square.vertices :=
    square_isSimplePositiveCycle.2.1
  let hEdges : ∀ i j : Fin 4, i ≠ j →
      square.edgeSet ℝ i ∩ square.edgeSet ℝ j =
        edgeEndpoints square i ∩ edgeEndpoints square j :=
    square_isSimplePositiveCycle.2.2.2.1
  let P : Schoenflies.PrePolygon 1 :=
    PolygonJordanBridgeScratch.toPrePolygon square hInjective hEdges
  let i : Fin 4 := 1
  refine ⟨P, finToZMod i, ?_⟩
  apply (isEarVertex_toPrePolygon_iff square hInjective hEdges i).mpr
  refine ⟨?_, ?_⟩
  · dsimp [i]
    norm_num [triangleFaceDet, earTriple, square, squareA, squareB, squareC,
      squareD, finRotate_apply, Fin.add_def, PlanarArea.det2]
  · intro j hjprev hji hjnext
    fin_cases j
    · exact (hjprev (by decide)).elim
    · exact (hji rfl).elim
    · exact (hjnext (by decide)).elim
    · dsimp [i] at ⊢
      change ¬ inTriangle squareA squareB squareC squareD
      norm_num [inTriangle, squareA, squareB, squareC, squareD,
        PlanarArea.det2]

#print axioms isDiagonal_pred_succ_of_isEarVertex

end MathLab.PolygonRearrangement.PolygonEarBaseDiagonalScratch
