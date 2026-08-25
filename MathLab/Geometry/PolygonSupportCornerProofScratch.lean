/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Math Lab formalization track
-/
import MathLab.Geometry.PolygonDiagonalSplitScratch
import MathLab.Geometry.PolygonDirectionCoordinateScratch
import MathLab.Geometry.PositiveEarFlatGeometryScratch

/-!
# Support minima are left turns

This file proves the local geometric sign lemma needed by the ear induction.
At a strict support minimum, a reflex turn would put the locally-left side of
the outgoing edge in the unbounded support half-plane.  A small segment in an
isolating vertex ball then joins an inside point to that unbounded half-plane,
contradicting boundedness of the Jordan inside.
-/

open Metric Set

noncomputable section

namespace MathLab.PolygonRearrangement.PolygonSupportCornerProofScratch

open PolygonDiagonalSplitScratch
open PolygonDirectionCoordinateScratch
open PolygonEarSelectorGeometryScratch
open PositiveEarFlatGeometryScratch

/-- At a strict reflex corner, local-left orientation on the outgoing edge
produces an inside point in the reflex wedge, arbitrarily close to the apex. -/
theorem exists_inside_reflex_wedge_point {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    (hreflex : cornerDet P i < 0)
    (hleft : BoundaryInsideLocallyLeft P)
    {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ Schoenflies.inside P.carrier,
      p ∈ Metric.ball (P.vertex i) r ∧
        PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) < 0 ∧
        0 < PlanarArea.det2
          (P.vertex (i + 1) - P.vertex i) (p - P.vertex i) := by
  let a := P.vertex (i - 1)
  let b := P.vertex i
  let c := P.vertex (i + 1)
  let d := c - b
  have hbcl : b ∈ closure (openSegment ℝ b c) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ b c)
  rw [Metric.mem_closure_iff] at hbcl
  obtain ⟨x, hxedge, hxbdist⟩ := hbcl r hr
  have hxball : x ∈ Metric.ball b r := by
    rw [Metric.mem_ball, dist_comm]
    exact hxbdist
  obtain ⟨u, v, hu, hv, huv, hxeq⟩ := hxedge
  have hxsub : x - b = v • (c - b) := by
    rw [← hxeq]
    have hu' : u = 1 - v := by linarith
    rw [hu']
    module
  have hxIn : PlanarArea.det2 (b - a) (x - b) < 0 := by
    rw [hxsub]
    have heq : PlanarArea.det2 (b - a) (v • (c - b)) =
        v * PlanarArea.det2 (b - a) (c - b) := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hv (by
      simpa only [cornerDet, a, b, c] using hreflex)
  obtain ⟨ε, hε, hlocal⟩ := hleft i x (by
    simpa only [b, c] using
      (show x ∈ openSegment ℝ b c from ⟨u, v, hu, hv, huv, hxeq⟩))
  let ν : E := Schoenflies.Plane.perp d
  let probe : ℝ → E := fun t => x + t • ν
  have hprobe0 : probe 0 = x := by simp [probe]
  have hcont : Continuous probe := by
    dsimp only [probe]
    fun_prop
  have hlim : Filter.Tendsto probe (nhds 0) (nhds x) := by
    have hca : ContinuousAt probe 0 := hcont.continuousAt
    rw [← hprobe0]
    exact hca
  have hεev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball x ε :=
    hlim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hrev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball b r :=
    hlim (Metric.isOpen_ball.mem_nhds hxball)
  have hdetCont : Continuous (fun y : E =>
      PlanarArea.det2 (b - a) (y - b)) := by
    unfold PlanarArea.det2
    fun_prop
  have hopenIn : IsOpen {y : E |
      PlanarArea.det2 (b - a) (y - b) < 0} :=
    isOpen_lt hdetCont continuous_const
  have hinev : ∀ᶠ t in nhds (0 : ℝ),
      PlanarArea.det2 (b - a) (probe t - b) < 0 :=
    hlim (hopenIn.mem_nhds hxIn)
  have hev : ∀ᶠ t in nhds (0 : ℝ),
      probe t ∈ Metric.ball x ε ∧
        probe t ∈ Metric.ball b r ∧
        PlanarArea.det2 (b - a) (probe t - b) < 0 :=
    hεev.and (hrev.and hinev)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hηball⟩ := hev
  let t := η / 2
  have ht : 0 < t := by
    dsimp only [t]
    linarith
  have htball : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_pos ht]
    dsimp only [t]
    linarith
  have hpall := hηball htball
  let p := probe t
  have hpOutAtX : 0 < PlanarArea.det2 d (p - x) := by
    have hpsub : p - x = t • ν := by
      simp only [p, probe]
      module
    rw [hpsub]
    have hscale : PlanarArea.det2 d (t • ν) =
        t * PlanarArea.det2 d ν := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hscale]
    have hperp : PlanarArea.det2 d ν = ‖d‖ ^ 2 := by
      change Schoenflies.Plane.det d (Schoenflies.Plane.perp d) = ‖d‖ ^ 2
      exact Schoenflies.Plane.det_perp_self d
    rw [hperp]
    have hdne : d ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hcb
      apply Schoenflies.ClosedPolygon.succ_ne_self i
      exact P.vertex_inj hcb
    exact mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hdne))
  have hpInside : p ∈ Schoenflies.inside P.carrier := by
    apply (hlocal p hpall.1).mpr
    simpa only [d] using hpOutAtX
  have hpOutAtB : 0 < PlanarArea.det2 d (p - b) := by
    have hsplit : p - b = (p - x) + (x - b) := by module
    rw [hsplit]
    have hadd : PlanarArea.det2 d ((p - x) + (x - b)) =
        PlanarArea.det2 d (p - x) + PlanarArea.det2 d (x - b) := by
      simp only [PlanarArea.det2, PiLp.add_apply]
      ring
    rw [hadd]
    have hzero : PlanarArea.det2 d (x - b) = 0 := by
      rw [hxsub]
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul, d]
      ring
    rw [hzero, add_zero]
    exact hpOutAtX
  exact ⟨p, hpInside, by simpa only [b] using hpall.2.1,
    by simpa only [a, b] using hpall.2.2,
    by simpa only [d, b, c] using hpOutAtB⟩

private theorem det2_affine_combo (d base p q : E) (u v : ℝ)
    (huv : u + v = 1) :
    PlanarArea.det2 d ((u • p + v • q) - base) =
      u * PlanarArea.det2 d (p - base) +
        v * PlanarArea.det2 d (q - base) := by
  have hv : v = 1 - u := by linarith
  subst v
  simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem positive_combo {u v A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : 0 < A) (hB : 0 < B) :
    0 < u * A + v * B := by
  by_cases hu0 : u = 0
  · subst u
    have hv1 : v = 1 := by linarith
    simpa only [zero_mul, zero_add, hv1, one_mul] using hB
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    exact add_pos_of_pos_of_nonneg (mul_pos hupos hA) (mul_nonneg hv hB.le)

private theorem negative_combo {u v A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : A < 0) (hB : B < 0) :
    u * A + v * B < 0 := by
  have h := positive_combo hu hv huv (neg_pos.mpr hA) (neg_pos.mpr hB)
  nlinarith

/-- A sufficiently small positive parameter can avoid one affine root for
each member of a finite family. -/
theorem exists_small_parameter_avoiding {n : ℕ}
    (A B : Fin n → ℝ) (hB : ∀ i, B i ≠ 0)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ t : ℝ, 0 < t ∧ t < bound ∧ ∀ i, A i + t * B i ≠ 0 := by
  classical
  let candidate : Fin (n + 1) → ℝ := fun k =>
    bound / ((k.val + 2 : ℕ) : ℝ)
  have hcandPos (k : Fin (n + 1)) : 0 < candidate k := by
    dsimp only [candidate]
    exact div_pos hbound (by positivity)
  have hcandLt (k : Fin (n + 1)) : candidate k < bound := by
    dsimp only [candidate]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k.val + 2 : ℕ))]
    have hk : (2 : ℝ) ≤ (k.val + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k.val
    nlinarith
  have hcandInjective : Function.Injective candidate := by
    intro k l hkl
    have hkden : (0 : ℝ) < (k.val + 2 : ℕ) := by positivity
    have hlden : (0 : ℝ) < (l.val + 2 : ℕ) := by positivity
    have hcross : bound * (l.val + 2 : ℕ) =
        bound * (k.val + 2 : ℕ) := by
      dsimp only [candidate] at hkl
      rw [div_eq_div_iff (ne_of_gt hkden) (ne_of_gt hlden)] at hkl
      exact hkl
    have hval : k.val = l.val := by
      have : (k.val + 2 : ℕ) = l.val + 2 := by
        exact_mod_cast (mul_left_cancel₀ (ne_of_gt hbound) hcross.symm)
      omega
    exact Fin.ext hval
  by_contra hnot
  push Not at hnot
  have hbad (k : Fin (n + 1)) :
      ∃ i : Fin n, A i + candidate k * B i = 0 := by
    exact hnot (candidate k) (hcandPos k) (hcandLt k)
  let bad : Fin (n + 1) → Fin n := fun k => (hbad k).choose
  have hbadEq (k : Fin (n + 1)) :
      A (bad k) + candidate k * B (bad k) = 0 := (hbad k).choose_spec
  have hbadInjective : Function.Injective bad := by
    intro k l hkl
    have hk := hbadEq k
    have hl := hbadEq l
    rw [hkl] at hk
    have hparam : candidate k = candidate l := by
      have hBne := hB (bad l)
      apply (mul_right_cancel₀ hBne)
      linarith
    exact hcandInjective hparam
  have hcard := Fintype.card_le_of_injective bad hbadInjective
  simp only [Fintype.card_fin] at hcard
  omega

/-- Translating all vertices by the same vector leaves the cyclic determinant
sum unchanged. -/
theorem sum_corner_det_translate {m : ℕ}
    (P : Schoenflies.PrePolygon m) (a : E) :
    (∑ i : ZMod (m + 3),
        PlanarArea.det2 (P.vertex i - a) (P.vertex (i + 1) - a)) =
      ∑ i : ZMod (m + 3),
        PlanarArea.det2 (P.vertex i) (P.vertex (i + 1)) := by
  simp only [PlanarArea.det2, PiLp.sub_apply]
  have hx : (∑ i : ZMod (m + 3), P.vertex (i + 1) 0) =
      ∑ i : ZMod (m + 3), P.vertex i 0 := by
    simpa only [Equiv.coe_addLeft, add_comm] using
      (Equiv.sum_comp (Equiv.addLeft (1 : ZMod (m + 3)))
        (fun i : ZMod (m + 3) => P.vertex i 0))
  have hy : (∑ i : ZMod (m + 3), P.vertex (i + 1) 1) =
      ∑ i : ZMod (m + 3), P.vertex i 1 := by
    simpa only [Equiv.coe_addLeft, add_comm] using
      (Equiv.sum_comp (Equiv.addLeft (1 : ZMod (m + 3)))
        (fun i : ZMod (m + 3) => P.vertex i 1))
  simp only [Finset.sum_sub_distrib, sub_mul, mul_sub]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hx, hy]
  ring

private theorem eq_smul_of_det2_eq_zero (u v : E) (hu : u ≠ 0)
    (hdet : PlanarArea.det2 u v = 0) : ∃ t : ℝ, v = t • u := by
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      intro hu1
      apply hu
      ext c
      fin_cases c
      · exact hu0
      · exact hu1
    refine ⟨v 1 / u 1, ?_⟩
    ext c
    fin_cases c
    · have hv0 : v 0 = 0 := by
        simp only [PlanarArea.det2, hu0, zero_mul] at hdet
        have hm : u 1 * v 0 = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left hu1
      simp [hv0, hu0]
    · change v 1 = (v 1 / u 1) * u 1
      field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext c
    fin_cases c
    · change v 0 = (v 0 / u 0) * u 0
      field_simp
    · simp only [PlanarArea.det2] at hdet
      change v 1 = (v 0 / u 0) * u 1
      field_simp
      linarith

/-- Positive shoelace area prevents all vertices from lying on the line of
any fixed polygon edge. -/
theorem exists_vertex_off_edge_line {m : ℕ}
    (P : Schoenflies.PrePolygon m)
    (hArea : 0 < prePolygonShoelace P)
    (e : ZMod (m + 3)) :
    ∃ w : ZMod (m + 3),
      PlanarArea.det2 (P.vertex (e + 1) - P.vertex e)
        (P.vertex w - P.vertex e) ≠ 0 := by
  let v := P.vertex (e + 1) - P.vertex e
  have hv : v ≠ 0 := sub_ne_zero.mpr (P.vertex_ne_succ e).symm
  by_contra hnot
  push Not at hnot
  have hterm (i : ZMod (m + 3)) :
      PlanarArea.det2 (P.vertex i - P.vertex e)
        (P.vertex (i + 1) - P.vertex e) = 0 := by
    obtain ⟨s, hs⟩ := eq_smul_of_det2_eq_zero v
      (P.vertex i - P.vertex e) hv (hnot i)
    obtain ⟨t, ht⟩ := eq_smul_of_det2_eq_zero v
      (P.vertex (i + 1) - P.vertex e) hv (hnot (i + 1))
    rw [hs, ht]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsumzero : (∑ i : ZMod (m + 3),
      PlanarArea.det2 (P.vertex i - P.vertex e)
        (P.vertex (i + 1) - P.vertex e)) = 0 := by
    exact Finset.sum_eq_zero fun i _ => hterm i
  have hsumpos : 0 < ∑ i : ZMod (m + 3),
      PlanarArea.det2 (P.vertex i) (P.vertex (i + 1)) := by
    unfold prePolygonShoelace at hArea
    nlinarith
  rw [← sum_corner_det_translate P (P.vertex e), hsumzero] at hsumpos
  exact (lt_irrefl 0 hsumpos)

/-- The reflex wedge is locally disjoint from the carrier.  This is the
sign-reversed incoming-edge companion to `corner_wedge_segment_off_carrier`. -/
theorem reflex_wedge_segment_off_carrier {m : ℕ}
    (P : Schoenflies.PrePolygon m) (i : ZMod (m + 3))
    {r : ℝ}
    (hsep : ∀ k : ZMod (m + 3), k ≠ i → k ≠ i - 1 →
      Disjoint (Metric.ball (P.vertex i) r) (P.edge k))
    {p q : E}
    (hpIn : PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) < 0)
    (hpOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (p - P.vertex i))
    (hqIn : PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) ≤ 0)
    (hqOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (q - P.vertex i))
    (hqNotIncoming : q ∉ P.edge (i - 1))
    (hpball : p ∈ Metric.ball (P.vertex i) r)
    (hqball : q ∈ Metric.ball (P.vertex i) r) :
    segment ℝ p q ⊆ P.carrierᶜ := by
  intro z hz
  have hzseg : z ∈ segment ℝ p q := hz
  obtain ⟨u, v, hu, hv, huv, hzeq⟩ := hz
  have hzInFormula : PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (z - P.vertex i) =
        u * PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) +
        v * PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) := by
    rw [← hzeq, det2_affine_combo _ _ _ _ _ _ huv]
  have hzOut : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (z - P.vertex i) := by
    rw [← hzeq, det2_affine_combo _ _ _ _ _ _ huv]
    exact positive_combo hu hv huv hpOut hqOut
  have hzball : z ∈ Metric.ball (P.vertex i) r :=
    (convex_ball (P.vertex i) r).segment_subset hpball hqball hzseg
  intro hzcarrier
  rcases Set.mem_iUnion.mp hzcarrier with ⟨k, hzk⟩
  by_cases hki : k = i
  · subst k
    obtain ⟨s, t, hs, ht, hst, hzt⟩ := hzk
    have hzero : PlanarArea.det2
        (P.vertex (i + 1) - P.vertex i) (z - P.vertex i) = 0 := by
      rw [← hzt]
      have hs' : s = 1 - t := by linarith
      rw [hs']
      simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  · by_cases hkip : k = i - 1
    · subst k
      rw [Schoenflies.PrePolygon.edge,
        show (i - 1 : ZMod (m + 3)) + 1 = i by ring] at hzk
      have hzkIncoming : z ∈ segment ℝ (P.vertex (i - 1)) (P.vertex i) := hzk
      obtain ⟨s, t, hs, ht, hst, hzt⟩ := hzk
      have hzero : PlanarArea.det2
          (P.vertex i - P.vertex (i - 1)) (z - P.vertex i) = 0 := by
        rw [← hzt]
        have hs' : s = 1 - t := by linarith
        rw [hs']
        simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      have hu0 : u = 0 := by
        by_contra hune
        have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hune)
        have hfirst : u * PlanarArea.det2
            (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) < 0 :=
          mul_neg_of_pos_of_neg hupos hpIn
        have hsecond : v * PlanarArea.det2
            (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hv hqIn
        rw [hzInFormula] at hzero
        linarith
      have hv1 : v = 1 := by linarith
      have hzq : z = q := by
        rw [← hzeq, hu0, hv1]
        simp
      apply hqNotIncoming
      rw [Schoenflies.PrePolygon.edge,
        show (i - 1 : ZMod (m + 3)) + 1 = i by ring]
      exact hzq ▸ hzkIncoming
    · exact Set.disjoint_left.mp (hsep k hki hkip) hzball hzk

/-- A listed vertex is a strict support minimum for the determinant-height
functional when every vertex is weakly above it and its two neighbours are
strictly above it. -/
def IsStrictPreSupportMinimum {m : ℕ}
    (P : Schoenflies.PrePolygon m) (u : E) (i : ZMod (m + 3)) : Prop :=
  (∀ j : ZMod (m + 3),
      Schoenflies.hgt u (P.vertex i) ≤ Schoenflies.hgt u (P.vertex j)) ∧
    Schoenflies.hgt u (P.vertex i) <
      Schoenflies.hgt u (P.vertex (i - 1)) ∧
    Schoenflies.hgt u (P.vertex i) <
      Schoenflies.hgt u (P.vertex (i + 1))

/-- Local-left orientation forces every strict global support minimum to be
non-reflex.  The proof uses only the literal Jordan inside and its boundedness. -/
theorem cornerDet_nonneg_of_strictPreSupportMinimum {m : ℕ}
    (P : Schoenflies.PrePolygon m)
    (hleft : BoundaryInsideLocallyLeft P)
    (u : E) (i : ZMod (m + 3))
    (hmin : IsStrictPreSupportMinimum P u i) :
    0 ≤ cornerDet P i := by
  by_contra hnonneg
  have hreflex : cornerDet P i < 0 := lt_of_not_ge hnonneg
  let a := P.vertex (i - 1)
  let b := P.vertex i
  let c := P.vertex (i + 1)
  let ein := b - a
  let d := c - b
  have heinHeight : Schoenflies.hgt u ein < 0 := by
    rw [Schoenflies.hgt_sub]
    simpa only [a, b] using sub_neg.mpr hmin.2.1
  have hdHeight : 0 < Schoenflies.hgt u d := by
    rw [Schoenflies.hgt_sub]
    simpa only [b, c] using sub_pos.mpr hmin.2.2
  have hein_ne : ein ≠ 0 := by
    intro hzero
    rw [hzero, Schoenflies.hgt_eq] at heinHeight
    norm_num at heinHeight
  have hcarrierHeight : ∀ z ∈ P.carrier,
      Schoenflies.hgt u b ≤ Schoenflies.hgt u z := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
    rw [Schoenflies.PrePolygon.edge] at hzk
    obtain ⟨s, t, hs, ht, hst, hzeq⟩ := hzk
    have hk := hmin.1 k
    have hk1 := hmin.1 (k + 1)
    have hheight : Schoenflies.hgt u z =
        s * Schoenflies.hgt u (P.vertex k) +
          t * Schoenflies.hgt u (P.vertex (k + 1)) := by
      rw [← hzeq]
      simp only [Schoenflies.hgt_eq, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hsnonneg : 0 ≤ s *
        (Schoenflies.hgt u (P.vertex k) - Schoenflies.hgt u b) :=
      mul_nonneg hs (sub_nonneg.mpr (by simpa only [b] using hk))
    have htnonneg : 0 ≤ t *
        (Schoenflies.hgt u (P.vertex (k + 1)) - Schoenflies.hgt u b) :=
      mul_nonneg ht (sub_nonneg.mpr (by simpa only [b] using hk1))
    have hdecomp :
        s * Schoenflies.hgt u (P.vertex k) +
              t * Schoenflies.hgt u (P.vertex (k + 1)) -
            Schoenflies.hgt u b =
          s * (Schoenflies.hgt u (P.vertex k) - Schoenflies.hgt u b) +
            t * (Schoenflies.hgt u (P.vertex (k + 1)) -
              Schoenflies.hgt u b) := by
      calc
        _ = s * (Schoenflies.hgt u (P.vertex k) - Schoenflies.hgt u b) +
              t * (Schoenflies.hgt u (P.vertex (k + 1)) -
                Schoenflies.hgt u b) +
              (s + t - 1) * Schoenflies.hgt u b := by ring
        _ = _ := by rw [hst]; ring
    rw [hheight]
    linarith
  obtain ⟨r, hr, hisolate⟩ := exists_vertex_isolating_ball P i
  obtain ⟨p, hpInside, hpball, hpIn, hpOut⟩ :=
    exists_inside_reflex_wedge_point P i hreflex hleft hr
  let s : ℝ := r / (2 * (‖ein‖ + 1))
  have hden : 0 < 2 * (‖ein‖ + 1) := by positivity
  have hs : 0 < s := by
    dsimp only [s]
    exact div_pos hr hden
  let q : E := b + s • ein
  have hqsub : q - b = s • ein := by
    simp only [q]
    module
  have hqHeight : Schoenflies.hgt u q < Schoenflies.hgt u b := by
    change Schoenflies.hgt u (b + s • ein) < Schoenflies.hgt u b
    rw [Schoenflies.hgt_add_smul]
    have hprod : s * Schoenflies.hgt u ein < 0 :=
      mul_neg_of_pos_of_neg hs heinHeight
    linarith
  have hqIn : PlanarArea.det2 ein (q - b) ≤ 0 := by
    rw [hqsub]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hqOut : 0 < PlanarArea.det2 d (q - b) := by
    rw [hqsub]
    have heq : PlanarArea.det2 d (s • ein) =
        s * PlanarArea.det2 d ein := by
      simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have hturn : 0 < PlanarArea.det2 d ein := by
      have hcorner : cornerDet P i = PlanarArea.det2 ein d := by
        rfl
      rw [hcorner] at hreflex
      simp only [PlanarArea.det2, PiLp.sub_apply] at hreflex ⊢
      linarith
    exact mul_pos hs hturn
  have hqball : q ∈ Metric.ball b r := by
    rw [Metric.mem_ball, dist_eq_norm, hqsub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    dsimp only [s]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg ein]
  have hqNotIncoming : q ∉ P.edge (i - 1) := by
    intro hqedge
    have hqcarrier : q ∈ P.carrier :=
      Set.mem_iUnion_of_mem (i - 1) hqedge
    exact (not_lt_of_ge (hcarrierHeight q hqcarrier)) hqHeight
  have hpIn' : PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (p - P.vertex i) < 0 := by
    simpa only [a, b, ein] using hpIn
  have hpOut' : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (p - P.vertex i) := by
    simpa only [b, c, d] using hpOut
  have hqIn' : PlanarArea.det2
      (P.vertex i - P.vertex (i - 1)) (q - P.vertex i) ≤ 0 := by
    simpa only [a, b, ein] using hqIn
  have hqOut' : 0 < PlanarArea.det2
      (P.vertex (i + 1) - P.vertex i) (q - P.vertex i) := by
    simpa only [b, c, d] using hqOut
  have hsegmentOff : segment ℝ p q ⊆ P.carrierᶜ :=
    reflex_wedge_segment_off_carrier P i hisolate hpIn' hpOut'
      hqIn' hqOut' hqNotIncoming
      (by simpa only [b] using hpball) (by simpa only [b] using hqball)
  have hsegmentComp : segment ℝ p q ⊆
      connectedComponentIn P.carrierᶜ p :=
    (convex_segment p q).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ p q) hsegmentOff
  have hpcomp : connectedComponentIn P.carrierᶜ p =
      Schoenflies.inside P.carrier :=
    P.isSeparating_carrier.connectedComponentIn_eq_inside hpInside
  have hqInside : q ∈ Schoenflies.inside P.carrier := by
    rw [← hpcomp]
    exact hsegmentComp (right_mem_segment ℝ p q)
  obtain ⟨C, hC⟩ := P.isSeparating_carrier.isBounded_inside.exists_norm_le
  have hqnorm : ‖q‖ ≤ C := hC q hqInside
  let t : ℝ := (C + ‖q‖ + 1) / ‖ein‖
  have ht : 0 ≤ t := by
    dsimp only [t]
    apply div_nonneg _ (norm_nonneg ein)
    nlinarith [norm_nonneg q]
  let y : E := q + t • ein
  have hyHeight : Schoenflies.hgt u y < Schoenflies.hgt u b := by
    change Schoenflies.hgt u (q + t • ein) < Schoenflies.hgt u b
    rw [Schoenflies.hgt_add_smul]
    have htprod : t * Schoenflies.hgt u ein ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht heinHeight.le
    linarith
  have hqyOff : segment ℝ q y ⊆ P.carrierᶜ := by
    intro z hz
    obtain ⟨α, β, hα, hβ, hαβ, hzeq⟩ := hz
    have hheight : Schoenflies.hgt u z =
        α * Schoenflies.hgt u q + β * Schoenflies.hgt u y := by
      rw [← hzeq]
      simp only [Schoenflies.hgt_eq, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hgap : 0 <
        α * (Schoenflies.hgt u b - Schoenflies.hgt u q) +
          β * (Schoenflies.hgt u b - Schoenflies.hgt u y) :=
      positive_combo hα hβ hαβ (sub_pos.mpr hqHeight) (sub_pos.mpr hyHeight)
    have hdecomp :
        Schoenflies.hgt u b -
            (α * Schoenflies.hgt u q + β * Schoenflies.hgt u y) =
          α * (Schoenflies.hgt u b - Schoenflies.hgt u q) +
            β * (Schoenflies.hgt u b - Schoenflies.hgt u y) := by
      calc
        _ = α * (Schoenflies.hgt u b - Schoenflies.hgt u q) +
              β * (Schoenflies.hgt u b - Schoenflies.hgt u y) +
              (1 - α - β) * Schoenflies.hgt u b := by ring
        _ = _ := by rw [show 1 - α - β = 0 by linarith]; ring
    have hzHeight : Schoenflies.hgt u z < Schoenflies.hgt u b := by
      rw [hheight]
      linarith
    intro hzcarrier
    exact (not_lt_of_ge (hcarrierHeight z hzcarrier)) hzHeight
  have hqyComp : segment ℝ q y ⊆
      connectedComponentIn P.carrierᶜ q :=
    (convex_segment q y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ q y) hqyOff
  have hqcomp : connectedComponentIn P.carrierᶜ q =
      Schoenflies.inside P.carrier :=
    P.isSeparating_carrier.connectedComponentIn_eq_inside hqInside
  have hyInside : y ∈ Schoenflies.inside P.carrier := by
    rw [← hqcomp]
    exact hqyComp (right_mem_segment ℝ q y)
  have hynorm : ‖y‖ ≤ C := hC y hyInside
  have htNorm : ‖t • ein‖ = t * ‖ein‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht]
  have hlow : t * ‖ein‖ - ‖q‖ ≤ ‖y‖ := by
    have htri := norm_sub_le y q
    change ‖q + t • ein - q‖ ≤ ‖y‖ + ‖q‖ at htri
    rw [add_sub_cancel_left, htNorm] at htri
    linarith
  have hmul : t * ‖ein‖ = C + ‖q‖ + 1 := by
    dsimp only [t]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hein_ne)
  rw [hmul] at hlow
  linarith

/-- The strict support inequalities rule out the degenerate case, so the
nonnegative corner above is in fact a strict left turn. -/
theorem cornerDet_pos_of_strictPreSupportMinimum {m : ℕ}
    (P : Schoenflies.PrePolygon m)
    (hleft : BoundaryInsideLocallyLeft P)
    (u : E) (i : ZMod (m + 3))
    (hmin : IsStrictPreSupportMinimum P u i) :
    0 < cornerDet P i := by
  have hnonneg :=
    cornerDet_nonneg_of_strictPreSupportMinimum P hleft u i hmin
  apply lt_of_le_of_ne hnonneg
  intro hzero
  let a := P.vertex (i - 1)
  let b := P.vertex i
  let c := P.vertex (i + 1)
  have hprevIdx : i - 1 ≠ i := by
    intro h
    exact Schoenflies.ClosedPolygon.one_ne_zero' (m := m) (by
      linear_combination -h)
  have hnextIdx : i ≠ i + 1 :=
    (Schoenflies.ClosedPolygon.succ_ne_self (m := m) i).symm
  have hpredNext : i - 1 ≠ i + 1 :=
    Schoenflies.PrePolygon.pred_ne_succ (m := m) i
  have hab : a ≠ b := fun h => hprevIdx (P.vertex_inj h)
  have hbc : b ≠ c := fun h => hnextIdx (P.vertex_inj h)
  have hac : a ≠ c := fun h => hpredNext (P.vertex_inj h)
  have hinter : segment ℝ a b ∩ segment ℝ b c =
      ({a, b} : Set E) ∩ ({b, c} : Set E) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈
          segment ℝ (P.vertex (i - 1)) (P.vertex ((i - 1) + 1)) ∩
            segment ℝ (P.vertex i) (P.vertex (i + 1)) := by
        simpa only [a, b, c,
          show (i - 1 : ZMod (m + 3)) + 1 = i by ring] using hx
      have hxFirst := P.edges_meet (i - 1) i hprevIdx hx'
      have hxSecond := P.edges_meet i (i - 1) hprevIdx.symm ⟨hx'.2, hx'.1⟩
      constructor
      · simpa only [a, b,
          show (i - 1 : ZMod (m + 3)) + 1 = i by ring] using hxFirst
      · simpa only [b, c] using hxSecond
    · intro x hx
      constructor
      · rcases hx.1 with (rfl | rfl)
        · exact left_mem_segment ℝ a b
        · exact right_mem_segment ℝ a b
      · rcases hx.2 with (rfl | rfl)
        · exact left_mem_segment ℝ b c
        · exact right_mem_segment ℝ b c
  have hbasezero : PlanarArea.det2 (b - a) (c - a) = 0 := by
    have hcorner : PlanarArea.det2 (b - a) (c - b) = 0 := by
      simpa only [cornerDet, a, b, c] using hzero.symm
    simp only [PlanarArea.det2, PiLp.sub_apply] at hcorner ⊢
    linarith
  have hbetween : Sbtw ℝ a b c :=
    sbtw_of_det2_eq_zero_of_adjacent_segment_intersection
      a b c hab hbc hac hinter hbasezero
  have hbseg : b ∈ segment ℝ a c := hbetween.1.mem_segment
  obtain ⟨s, t, hs, ht, hst, hbeq⟩ := hbseg
  have hheight : Schoenflies.hgt u b =
      s * Schoenflies.hgt u a + t * Schoenflies.hgt u c := by
    rw [← hbeq]
    simp only [Schoenflies.hgt_eq, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hgap : 0 <
      s * (Schoenflies.hgt u a - Schoenflies.hgt u b) +
        t * (Schoenflies.hgt u c - Schoenflies.hgt u b) :=
    positive_combo hs ht hst
      (sub_pos.mpr (by simpa only [a, b] using hmin.2.1))
      (sub_pos.mpr (by simpa only [b, c] using hmin.2.2))
  have hdecomp :
      Schoenflies.hgt u b -
          (s * Schoenflies.hgt u a + t * Schoenflies.hgt u c) =
        -(s * (Schoenflies.hgt u a - Schoenflies.hgt u b) +
          t * (Schoenflies.hgt u c - Schoenflies.hgt u b)) := by
    calc
      _ = -(s * (Schoenflies.hgt u a - Schoenflies.hgt u b) +
            t * (Schoenflies.hgt u c - Schoenflies.hgt u b)) +
            (1 - s - t) * Schoenflies.hgt u b := by ring
      _ = _ := by rw [show 1 - s - t = 0 by linarith]; ring
  linarith

/-- Every positive, locally-left `PrePolygon` has a strict convex corner
avoiding both endpoints of any prescribed edge.  A small generic perturbation
of that edge's direction exposes a different vertex and makes both adjacent
support inequalities strict. -/
theorem exists_strictConvexCorner_avoiding_edge {m : ℕ}
    (P : Schoenflies.PrePolygon m)
    (hArea : 0 < prePolygonShoelace P)
    (hleft : BoundaryInsideLocallyLeft P)
    (e : ZMod (m + 3)) :
    ∃ i : ZMod (m + 3),
      0 < cornerDet P i ∧ i ≠ e ∧ i ≠ e + 1 := by
  classical
  let v := P.vertex (e + 1) - P.vertex e
  have hv : v ≠ 0 := sub_ne_zero.mpr (P.vertex_ne_succ e).symm
  obtain ⟨w, hw⟩ := exists_vertex_off_edge_line P hArea e
  have hw' : PlanarArea.det2 v (P.vertex w - P.vertex e) ≠ 0 := by
    simpa only [v] using hw
  let base : E := if PlanarArea.det2 v (P.vertex w - P.vertex e) < 0
    then v else -v
  have hbaseDiff : Schoenflies.hgt base (P.vertex w - P.vertex e) < 0 := by
    dsimp only [base]
    split_ifs with hneg
    · simpa only [Schoenflies.hgt, Schoenflies.Plane.det,
        PlanarArea.det2] using hneg
    · have hpos : 0 < PlanarArea.det2 v (P.vertex w - P.vertex e) :=
        lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hw')
      have heq : Schoenflies.hgt (-v) (P.vertex w - P.vertex e) =
          -PlanarArea.det2 v (P.vertex w - P.vertex e) := by
        simp only [Schoenflies.hgt, Schoenflies.Plane.det,
          PlanarArea.det2, PiLp.neg_apply]
        ring
      rw [heq]
      linarith
  have hbaseWltE : Schoenflies.hgt base (P.vertex w) <
      Schoenflies.hgt base (P.vertex e) := by
    rw [← sub_neg, ← Schoenflies.hgt_sub]
    exact hbaseDiff
  have hbaseEdgeZero : Schoenflies.hgt base v = 0 := by
    dsimp only [base]
    split_ifs <;>
      simp only [Schoenflies.hgt, Schoenflies.Plane.det,
        PlanarArea.det2, PiLp.neg_apply] <;> ring
  have hbaseEndpoints : Schoenflies.hgt base (P.vertex (e + 1)) =
      Schoenflies.hgt base (P.vertex e) := by
    have hsub := Schoenflies.hgt_sub base (P.vertex (e + 1)) (P.vertex e)
    rw [show P.vertex (e + 1) - P.vertex e = v by rfl,
      hbaseEdgeZero] at hsub
    linarith
  have hbaseWltNext : Schoenflies.hgt base (P.vertex w) <
      Schoenflies.hgt base (P.vertex (e + 1)) := by
    rw [hbaseEndpoints]
    exact hbaseWltE
  obtain ⟨g, hg, hgeneric⟩ := P.exists_direction_pieces
  have hgEdge (i : ZMod (m + 3)) :
      Schoenflies.hgt g (P.vertex (i + 1) - P.vertex i) ≠ 0 := by
    rw [Schoenflies.hgt_sub]
    exact sub_ne_zero.mpr
      (hgeneric (P.vertex i, P.vertex (i + 1)) (P.mem_pieces i)).symm
  let gapE := Schoenflies.hgt base (P.vertex e) -
    Schoenflies.hgt base (P.vertex w)
  let gapNext := Schoenflies.hgt base (P.vertex (e + 1)) -
    Schoenflies.hgt base (P.vertex w)
  have hgapE : 0 < gapE := sub_pos.mpr hbaseWltE
  have hgapNext : 0 < gapNext := sub_pos.mpr hbaseWltNext
  let diffE := Schoenflies.hgt g (P.vertex w) -
    Schoenflies.hgt g (P.vertex e)
  let diffNext := Schoenflies.hgt g (P.vertex w) -
    Schoenflies.hgt g (P.vertex (e + 1))
  let M : ℝ := |diffE| + |diffNext| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let bound : ℝ := min gapE gapNext / M
  have hbound : 0 < bound := by
    dsimp only [bound]
    exact div_pos (lt_min hgapE hgapNext) hM
  let A : Fin (m + 3) → ℝ := fun k =>
    let z : ZMod (m + 3) := k.val
    Schoenflies.hgt base (P.vertex (z + 1) - P.vertex z)
  let B : Fin (m + 3) → ℝ := fun k =>
    let z : ZMod (m + 3) := k.val
    Schoenflies.hgt g (P.vertex (z + 1) - P.vertex z)
  have hB (k : Fin (m + 3)) : B k ≠ 0 := by
    simpa only [B] using hgEdge ((k.val : ℕ) : ZMod (m + 3))
  obtain ⟨t, ht, htBound, htAvoid⟩ :=
    exists_small_parameter_avoiding A B hB hbound
  let u : E := base + t • g
  have hheightExpand (x : E) :
      Schoenflies.hgt u x =
        Schoenflies.hgt base x + t * Schoenflies.hgt g x := by
    simp only [u, Schoenflies.hgt_eq, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hdiffELt : t * diffE < gapE := by
    have hdiffAbs : diffE ≤ |diffE| := le_abs_self diffE
    have habsM : |diffE| ≤ M := by
      dsimp only [M]
      nlinarith [abs_nonneg diffNext]
    have hmul₁ : t * diffE ≤ t * |diffE| :=
      mul_le_mul_of_nonneg_left hdiffAbs ht.le
    have hmul₂ : t * |diffE| ≤ t * M :=
      mul_le_mul_of_nonneg_left habsM ht.le
    have htM : t * M < min gapE gapNext := by
      have := (lt_div_iff₀ hM).mp htBound
      simpa only [bound] using this
    exact lt_of_le_of_lt (hmul₁.trans hmul₂)
      (lt_of_lt_of_le htM (min_le_left _ _))
  have hdiffNextLt : t * diffNext < gapNext := by
    have hdiffAbs : diffNext ≤ |diffNext| := le_abs_self diffNext
    have habsM : |diffNext| ≤ M := by
      dsimp only [M]
      nlinarith [abs_nonneg diffE]
    have hmul₁ : t * diffNext ≤ t * |diffNext| :=
      mul_le_mul_of_nonneg_left hdiffAbs ht.le
    have hmul₂ : t * |diffNext| ≤ t * M :=
      mul_le_mul_of_nonneg_left habsM ht.le
    have htM : t * M < min gapE gapNext := by
      have := (lt_div_iff₀ hM).mp htBound
      simpa only [bound] using this
    exact lt_of_le_of_lt (hmul₁.trans hmul₂)
      (lt_of_lt_of_le htM (min_le_right _ _))
  have huWltE : Schoenflies.hgt u (P.vertex w) <
      Schoenflies.hgt u (P.vertex e) := by
    rw [hheightExpand, hheightExpand]
    dsimp only [gapE, diffE] at hdiffELt
    linarith
  have huWltNext : Schoenflies.hgt u (P.vertex w) <
      Schoenflies.hgt u (P.vertex (e + 1)) := by
    rw [hheightExpand, hheightExpand]
    dsimp only [gapNext, diffNext] at hdiffNextLt
    linarith
  have huEdgeNe (z : ZMod (m + 3)) :
      Schoenflies.hgt u (P.vertex z) ≠
        Schoenflies.hgt u (P.vertex (z + 1)) := by
    have hzval : (((z.val : ℕ) : ZMod (m + 3))) = z :=
      ZMod.natCast_zmod_val z
    have havoid := htAvoid ⟨z.val, ZMod.val_lt z⟩
    have hdiff : Schoenflies.hgt u
        (P.vertex (z + 1) - P.vertex z) ≠ 0 := by
      simpa only [A, B, hheightExpand, hzval] using havoid
    rw [Schoenflies.hgt_sub] at hdiff
    exact fun hEq => hdiff (sub_eq_zero.mpr hEq.symm)
  have huniv : (Finset.univ : Finset (ZMod (m + 3))).Nonempty :=
    ⟨0, Finset.mem_univ 0⟩
  obtain ⟨i, -, hiMin⟩ := Finset.exists_min_image Finset.univ
    (fun z : ZMod (m + 3) => Schoenflies.hgt u (P.vertex z)) huniv
  have hiSupport : IsStrictPreSupportMinimum P u i := by
    refine ⟨fun z => hiMin z (Finset.mem_univ z), ?_, ?_⟩
    · apply lt_of_le_of_ne
        (hiMin (i - 1) (Finset.mem_univ _))
      have hne := huEdgeNe (i - 1)
      simpa only [show (i - 1 : ZMod (m + 3)) + 1 = i by ring] using hne.symm
    · exact lt_of_le_of_ne
        (hiMin (i + 1) (Finset.mem_univ _)) (huEdgeNe i)
  have hie : i ≠ e := by
    intro h
    subst i
    exact (not_lt_of_ge (hiMin w (Finset.mem_univ w))) huWltE
  have hie1 : i ≠ e + 1 := by
    intro h
    subst i
    exact (not_lt_of_ge (hiMin w (Finset.mem_univ w))) huWltNext
  exact ⟨i, cornerDet_pos_of_strictPreSupportMinimum P hleft u i hiSupport,
    hie, hie1⟩

#print axioms exists_inside_reflex_wedge_point
#print axioms reflex_wedge_segment_off_carrier
#print axioms cornerDet_nonneg_of_strictPreSupportMinimum
#print axioms cornerDet_pos_of_strictPreSupportMinimum
#print axioms exists_strictConvexCorner_avoiding_edge

end MathLab.PolygonRearrangement.PolygonSupportCornerProofScratch
